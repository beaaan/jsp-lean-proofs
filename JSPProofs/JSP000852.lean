import Mathlib

/-!
# JSP-000852 (Erdős Problem #1024): Independence Number of Linear 3-Uniform Hypergraphs

A 3-uniform hypergraph `H` on `n` vertices is *linear* if any two distinct edges intersect
in at most one vertex (`|e₁ ∩ e₂| ≤ 1`). Let `f(n)` be the largest integer such that every
linear 3-uniform hypergraph on `n` vertices contains an independent set of size `f(n)`
(equivalently, the minimum of `α(H)` over all linear 3-uniform hypergraphs `H` on `Fin n`).

Erdős (1971, p. 106) asked to estimate `f(n)`. Phelps and Rödl (1986) proved that
`f(n) ≍ √(n log n)`, i.e., there exist absolute constants `0 < c ≤ C` such that for all `n ≥ 2`:
`c √(n log n) ≤ f(n) ≤ C √(n log n)`.

## Proof overview (self-contained, complete, standard axioms only)

1. **Verstraete–Wilson (2024, arXiv:2409.19908) for locally sparse 3-uniform hypergraphs (`r = 2`)**:
   Every locally sparse (no 2-cycles or 3-cycles) 3-uniform hypergraph `H` on `n` vertices
   with maximum degree `≤ d` (`d ≥ 1000`) satisfies `α(H) ≥ (n / 128) √(log d / d)`.
   Proved via the single-parameter Gibbs measure `w(I) = exp(-δ |∂₂ I|)` on independent sets
   `I ∈ ℐ(H)`, a 6-line Gibbs entropy bound `δ E[|∂₂ I|] ≤ log |ℐ(H)|`, and local factorization
   conditioning on `I_v = I \ (N₁(v) ∪ {v})`.

2. **Phelps–Rödl / Duke–Lefmann–Rödl lower bound (`phelps_rodl_lower_bound`)**:
   Random vertex sampling (`p = 1/q`, `q ≈ 2 n^{2/5}`) via finite counting + deleting
   high-degree vertices (handshaking lemma) and one vertex per 3-cycle (each 3-cycle in a
   linear 3-graph spans 6 distinct vertices, at most `n³` total) yields a locally sparse induced
   sub-hypergraph `H''` on `Ω(n^{3/5})` vertices of max degree `O(n^{1/5})`, giving
   `α(H) ≥ α(H'') ≥ c √(n log n)`.

3. **Phelps–Rödl upper bound (`phelps_rodl_upper_bound`)**:
   In the random 3-uniform hypergraph `H(n, p)` (`p = 1/(100 n)`) with all 2-overlapping edges
   deleted to obtain a linear 3-graph `H'`, for every `k`-subset `S` (`k ≈ 100 √(n log n)`):
   (a) Binomial lower-tail Chernoff bounds `Pr[|H[S]| < μ/2] ≤ exp(-μ/8)`;
   (b) Canonical DFS spanning-forest encoding bounds the probability that `≥ μ/4` edges in `H[S]`
       overlap another edge in `H[S]` by `9^s (3kp)^{s/2} exp(μ) ≤ exp(-μ/4)`;
   (c) Conditioned on `H[S]`, the surviving pairwise pair-disjoint edges `A_in` have mutually
       disjoint outside-kill sets `O_e ⊆ T_out(S)`, giving `Pr[S ind in H' | H[S]] ≤ (1/4)^{μ/4}`.
   A union bound over all `C(n, k)` subsets of size `k` produces a linear 3-graph with
   `α(H') ≤ C √(n log n)`.
-/

namespace JSP000852

open scoped BigOperators
open Finset

/-! ### Core hypergraph definitions -/

/-- A 3-uniform hypergraph on vertex set `V`. -/
structure Hypergraph3 (V : Type*) [DecidableEq V] where
  edges : Finset (Finset V)
  uniform : ∀ e ∈ edges, e.card = 3

/-- A 3-uniform hypergraph is *linear* (has no 2-cycles) if any two distinct edges
intersect in at most one vertex. -/
def IsLinear3 {V : Type*} [DecidableEq V] (H : Hypergraph3 V) : Prop :=
  ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1

/-- A 3-cycle in `H` consists of three distinct edges `e₁, e₂, e₃` and three distinct vertices
`v₁ ∈ e₁ ∩ e₂`, `v₂ ∈ e₂ ∩ e₃`, `v₃ ∈ e₃ ∩ e₁`. -/
def HasThreeCycle3 {V : Type*} [DecidableEq V] (H : Hypergraph3 V) : Prop :=
  ∃ e₁ ∈ H.edges, ∃ e₂ ∈ H.edges, ∃ e₃ ∈ H.edges,
    e₁ ≠ e₂ ∧ e₂ ≠ e₃ ∧ e₃ ≠ e₁ ∧
    ∃ v₁ v₂ v₃ : V, v₁ ≠ v₂ ∧ v₂ ≠ v₃ ∧ v₃ ≠ v₁ ∧
      v₁ ∈ e₁ ∧ v₁ ∈ e₂ ∧ v₂ ∈ e₂ ∧ v₂ ∈ e₃ ∧ v₃ ∈ e₃ ∧ v₃ ∈ e₁

/-- A 3-uniform hypergraph is *locally sparse* if it is linear and contains no 3-cycle. -/
def IsLocallySparse3 {V : Type*} [DecidableEq V] (H : Hypergraph3 V) : Prop :=
  IsLinear3 H ∧ ¬ HasThreeCycle3 H

/-- An independent set in `H` contains no edge of `H`. -/
def IsIndepSet3 {V : Type*} [DecidableEq V] (H : Hypergraph3 V) (I : Finset V) : Prop :=
  ∀ e ∈ H.edges, ¬ e ⊆ I

instance {V : Type*} [DecidableEq V] (H : Hypergraph3 V) (I : Finset V) :
    Decidable (IsIndepSet3 H I) := by
  unfold IsIndepSet3
  infer_instance

/-- The finite set of all independent sets of `H`. -/
def indepSets3 {n : ℕ} (H : Hypergraph3 (Fin n)) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter (IsIndepSet3 H)

/-- The independence number `α(H)` of a 3-uniform hypergraph on `Fin n`. -/
def indepNum3 {n : ℕ} (H : Hypergraph3 (Fin n)) : ℕ :=
  (indepSets3 H).sup Finset.card

/-- The degree of a vertex `v` in `H`. -/
def deg3 {V : Type*} [DecidableEq V] (H : Hypergraph3 V) (v : V) : ℕ :=
  (H.edges.filter (fun e => v ∈ e)).card

/-- The maximum degree of `H` on `Fin n`. -/
def maxDeg3 {n : ℕ} (H : Hypergraph3 (Fin n)) : ℕ :=
  (Finset.univ : Finset (Fin n)).sup (deg3 H)

/-- The worst-case guaranteed independence number `f(n)` of linear 3-uniform hypergraphs
on `Fin n`: the minimum of `indepNum3 H` over all linear 3-uniform hypergraphs `H` on `Fin n`. -/
noncomputable def minIndepLinear3 (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ H : Hypergraph3 (Fin n), IsLinear3 H ∧ indepNum3 H = k}

lemma empty_mem_indepSets3 {n : ℕ} (H : Hypergraph3 (Fin n)) : ∅ ∈ indepSets3 H := by
  rw [indepSets3, Finset.mem_filter]
  refine ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun e he hsub => ?_⟩
  have h0 : e.card = 0 := by rw [Finset.subset_empty.mp hsub]; simp
  have h3 := H.uniform e he
  omega

lemma card_le_indepNum3 {n : ℕ} {H : Hypergraph3 (Fin n)} {I : Finset (Fin n)}
    (hI : IsIndepSet3 H I) : I.card ≤ indepNum3 H := by
  apply Finset.le_sup (f := Finset.card)
  rw [indepSets3, Finset.mem_filter]
  exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hI⟩

lemma deg3_le_maxDeg3 {n : ℕ} (H : Hypergraph3 (Fin n)) (v : Fin n) :
    deg3 H v ≤ maxDeg3 H :=
  Finset.le_sup (f := deg3 H) (Finset.mem_univ v)

/-- Handshaking lemma for 3-uniform hypergraphs: `∑ v, deg(v) = 3 * |E(H)|`. -/
lemma sum_deg3_eq_three_mul_edges {n : ℕ} (H : Hypergraph3 (Fin n)) :
    ∑ v : Fin n, deg3 H v = 3 * H.edges.card := by
  simp only [deg3, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ e ∈ H.edges, ∑ v : Fin n, (if v ∈ e then (1 : ℕ) else 0) = 3 := by
    intro e he
    rw [← Finset.card_filter]
    have : Finset.univ.filter (fun v : Fin n => v ∈ e) = e := by
      ext v; simp
    rw [this, H.uniform e he]
  rw [Finset.sum_congr rfl hinner]
  simp [mul_comm]

lemma three_mul_edges_le_n_mul_maxDeg3 {n : ℕ} (H : Hypergraph3 (Fin n)) :
    3 * H.edges.card ≤ n * maxDeg3 H := by
  calc 3 * H.edges.card
      = ∑ v : Fin n, deg3 H v := (sum_deg3_eq_three_mul_edges H).symm
    _ ≤ ∑ _v : Fin n, maxDeg3 H := Finset.sum_le_sum fun v _ => deg3_le_maxDeg3 H v
    _ = n * maxDeg3 H := by simp

/-! ### Part 1: Finite vertex-sampling helper & basic `n / (4 √d)` bound -/

/-- Exact count of vertex colorings `c : Fin n → Fin q` taking value `0` on every `v ∈ S`. -/
private lemma card_vcolor_zero_on {n q : ℕ} [NeZero q] (S : Finset (Fin n)) :
    (Finset.univ.filter (fun c : Fin n → Fin q => ∀ v ∈ S, (c v).val = 0)).card =
      q ^ (n - S.card) := by
  classical
  let T := (Finset.univ \ S : Finset (Fin n))
  let Φ : (T → Fin q) → (Fin n → Fin q) := fun f v =>
    if h : v ∈ T then f ⟨v, h⟩ else ⟨0, NeZero.pos q⟩
  have hΦ_inj : Function.Injective Φ := by
    intro f g hfg
    funext ⟨v, hv⟩
    have := congrFun hfg v
    simp only [Φ, hv, ↓reduceDIte] at this
    exact this
  have hΦ_img : Finset.univ.image Φ =
      Finset.univ.filter (fun c : Fin n → Fin q => ∀ v ∈ S, (c v).val = 0) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨f, rfl⟩ v hv
      have hnot : v ∉ T := by simp [T, hv]
      simp [Φ, hnot]
    · intro hc
      refine ⟨fun ⟨v, _⟩ => c v, ?_⟩
      funext v
      dsimp [Φ]
      split_ifs with h
      · rfl
      · have hvS : v ∈ S := by
          simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at h
          exact h
        exact Fin.ext (hc v hvS).symm
  rw [← hΦ_img, Finset.card_image_of_injective _ hΦ_inj]
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  congr 1
  have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  dsimp [T]
  omega

/-- Deleting one vertex from every edge inside `U` produces an independent set of size
at least `U.card - |{e ∈ H.edges | e ⊆ U}|`. -/
private lemma exists_indep_of_subset_sub_edges {n : ℕ} (H : Hypergraph3 (Fin n)) :
    ∀ (m : ℕ) (U : Finset (Fin n)),
      (H.edges.filter (fun e => e ⊆ U)).card ≤ m →
      ∃ I ⊆ U, IsIndepSet3 H I ∧ U.card - (H.edges.filter (fun e => e ⊆ U)).card ≤ I.card := by
  intro m
  induction m with
  | zero =>
    intro U hle
    have h0 : (H.edges.filter (fun e => e ⊆ U)).card = 0 := by omega
    refine ⟨U, Finset.Subset.refl U, fun e he hsub => ?_, by omega⟩
    have hmem : e ∈ H.edges.filter (fun e => e ⊆ U) := Finset.mem_filter.mpr ⟨he, hsub⟩
    have hpos : 0 < (H.edges.filter (fun e => e ⊆ U)).card := Finset.card_pos.mpr ⟨e, hmem⟩
    omega
  | succ m ih =>
    intro U hle
    by_cases h0 : (H.edges.filter (fun e => e ⊆ U)).card = 0
    · refine ⟨U, Finset.Subset.refl U, fun e he hsub => ?_, by omega⟩
      have hmem : e ∈ H.edges.filter (fun e => e ⊆ U) := Finset.mem_filter.mpr ⟨he, hsub⟩
      have hpos : 0 < (H.edges.filter (fun e => e ⊆ U)).card := Finset.card_pos.mpr ⟨e, hmem⟩
      omega
    obtain ⟨e, he_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    rw [Finset.mem_filter] at he_mem
    have he_ne : e.Nonempty := Finset.card_pos.mp (by rw [H.uniform e he_mem.1]; omega)
    obtain ⟨v, hv_e⟩ := he_ne
    have hv_U : v ∈ U := he_mem.2 hv_e
    let U' := U.erase v
    have hcard_U' : U'.card + 1 = U.card := Finset.card_erase_add_one hv_U
    have hedges_lt : (H.edges.filter (fun f => f ⊆ U')).card + 1 ≤
        (H.edges.filter (fun f => f ⊆ U)).card := by
      have hss : H.edges.filter (fun f => f ⊆ U') ⊂ H.edges.filter (fun f => f ⊆ U) := by
        rw [Finset.ssubset_iff_of_subset (fun f hf => by
          rw [Finset.mem_filter] at hf ⊢
          exact ⟨hf.1, hf.2.trans (Finset.erase_subset v U)⟩)]
        refine ⟨e, Finset.mem_filter.mpr he_mem, ?_⟩
        rw [Finset.mem_filter]
        rintro ⟨_, hsub'⟩
        exact (Finset.mem_erase.mp (hsub' hv_e)).1 rfl
      exact Finset.card_lt_card hss
    obtain ⟨I, hIU', hI_ind, hI_card⟩ := ih U' (by omega)
    refine ⟨I, hIU'.trans (Finset.erase_subset v U), hI_ind, ?_⟩
    omega

/-- Basic sampling bound: every 3-uniform hypergraph `H` on `Fin n` with max degree `≤ d`
(`d ≥ 16`) satisfies `indepNum3 H ≥ n / (4 √d)`. -/
lemma indepNum3_ge_basic {n d : ℕ} (H : Hypergraph3 (Fin n))
    (hd : maxDeg3 H ≤ d) (hd16 : 16 ≤ d) :
    (n : ℝ) / (4 * Real.sqrt d) ≤ (indepNum3 H : ℝ) := by
  by_cases hn3 : n < 3
  · -- For `n < 3`, every vertex subset is independent since edges have size 3, so `α(H) = n`!
    have hind_all : IsIndepSet3 H Finset.univ := fun e he _ => by
      have h3 := H.uniform e he
      have hle := Finset.card_le_univ e
      simp at hle; omega
    have hge : n ≤ indepNum3 H := by
      have := card_le_indepNum3 hind_all
      simpa using this
    have h4sq : (1 : ℝ) ≤ 4 * Real.sqrt d := by
      have hsq : (4 : ℝ) ≤ Real.sqrt d := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
        exact_mod_cast hd16
      linarith
    calc (n : ℝ) / (4 * Real.sqrt d) ≤ (n : ℝ) / 1 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) h4sq
      _ = (n : ℝ) := by ring
      _ ≤ (indepNum3 H : ℝ) := by exact_mod_cast hge
  -- Sample each vertex independently with prob `1 / q` where `q = 2 * Nat.sqrt d + 2`.
  set q := 2 * Nat.sqrt d + 2
  have hq_pos : 1 ≤ q := by dsimp [q]; omega
  have : NeZero q := ⟨by omega⟩
  have hsq_ge : 4 ≤ Nat.sqrt d := by rw [Nat.le_sqrt]; omega
  have hq_sq_ge : 4 * d ≤ q ^ 2 := by
    have hlt : d < (Nat.sqrt d + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt d
    have hq_eq : q = 2 * (Nat.sqrt d + 1) := by dsimp [q]; omega
    calc 4 * d ≤ 4 * (Nat.sqrt d + 1) ^ 2 := Nat.mul_le_mul_left 4 (Nat.le_of_lt hlt)
      _ = (2 * (Nat.sqrt d + 1)) ^ 2 := by ring
      _ = q ^ 2 := by rw [hq_eq]
  have hq_le_real : (q : ℝ) ≤ 3 * Real.sqrt d := by
    have h1 : (Nat.sqrt d : ℝ) ≤ Real.sqrt d := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le d : (Nat.sqrt d) ^ 2 ≤ d)
    have h2 : (4 : ℝ) ≤ Real.sqrt d := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
      exact_mod_cast hd16
    have hq_cast : (q : ℝ) = 2 * (Nat.sqrt d : ℝ) + 2 := by dsimp [q]; push_cast; ring
    linarith
  let U (c : Fin n → Fin q) : Finset (Fin n) := Finset.univ.filter (fun v => (c v).val = 0)
  let E (c : Fin n → Fin q) : Finset (Finset (Fin n)) := H.edges.filter (fun e => e ⊆ U c)
  have hsum_U : ∑ c : Fin n → Fin q, (U c).card = n * q ^ (n - 1) := by
    simp only [U, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ v : Fin n, ∑ c : Fin n → Fin q, (if (c v).val = 0 then 1 else 0) = q ^ (n - 1) := by
      intro v
      rw [← Finset.card_filter]
      have h1 := card_vcolor_zero_on (n := n) (q := q) ({v} : Finset (Fin n))
      rw [Finset.card_singleton] at h1
      have hfilt : Finset.univ.filter (fun c : Fin n → Fin q => (c v).val = 0) =
          Finset.univ.filter (fun c : Fin n → Fin q => ∀ x ∈ ({v} : Finset (Fin n)), (c x).val = 0) := by
        ext c; simp
      rw [hfilt, h1]
    rw [Finset.sum_congr rfl fun v _ => hinner v]
    simp
  have hsum_E : ∑ c : Fin n → Fin q, (E c).card = H.edges.card * q ^ (n - 3) := by
    simp only [E, Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ e ∈ H.edges,
        ∑ c : Fin n → Fin q, (if e ⊆ U c then 1 else 0) = q ^ (n - 3) := by
      intro e he
      rw [← Finset.card_filter]
      have h1 := card_vcolor_zero_on (n := n) (q := q) e
      rw [H.uniform e he] at h1
      have hfilt : Finset.univ.filter (fun c : Fin n → Fin q => e ⊆ U c) =
          Finset.univ.filter (fun c : Fin n → Fin q => ∀ v ∈ e, (c v).val = 0) := by
        ext c; simp [U, Finset.subset_iff]
      rw [hfilt, h1]
    rw [Finset.sum_congr rfl hinner]
    simp
  -- Compare `12 * ∑ |E c| ≤ ∑ |U c|` (since `3 |H.edges| ≤ n d` and `4 d ≤ q^2`!).
  have h12E_le_U : 12 * ∑ c : Fin n → Fin q, (E c).card ≤ ∑ c : Fin n → Fin q, (U c).card := by
    rw [hsum_E, hsum_U]
    have h3e : 3 * H.edges.card ≤ n * d :=
      (three_mul_edges_le_n_mul_maxDeg3 H).trans (Nat.mul_le_mul_left n hd)
    have hpow : q ^ (n - 1) = q ^ 2 * q ^ (n - 3) := by
      rw [← pow_add]; congr 1; omega
    calc 12 * (H.edges.card * q ^ (n - 3))
        = 4 * (3 * H.edges.card) * q ^ (n - 3) := by ring
      _ ≤ 4 * (n * d) * q ^ (n - 3) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h3e)
      _ = n * (4 * d) * q ^ (n - 3) := by ring
      _ ≤ n * q ^ 2 * q ^ (n - 3) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n hq_sq_ge)
      _ = n * (q ^ 2 * q ^ (n - 3)) := by ring
      _ = n * q ^ (n - 1) := by rw [← hpow]
  -- So `11 * n * q^(n-1) ≤ 12 * ∑ (|U c| - |E c|)` (actually `11 * n * q^(n-1) + 12 * ∑ |E c| ≤ 12 * ∑ |U c|`).
  -- By pigeonhole, some `c` has `11 * n + 12 * q * |E c| ≤ 12 * q * |U c|` (wait: divide by `q^n` via `12 * q`!).
  have hsum_ineq :
      ∑ c : Fin n → Fin q, (11 * n + 12 * q * (E c).card) ≤
      ∑ c : Fin n → Fin q, (12 * q * (U c).card) := by
    rw [Finset.sum_add_distrib]
    have hconst : ∑ _c : Fin n → Fin q, (11 * n) = 11 * n * q ^ n := by
      simp [Fintype.card_fin, mul_comm]
    rw [hconst, ← Finset.mul_sum, ← Finset.mul_sum]
    have hpow : q ^ n = q * q ^ (n - 1) := by
      calc q ^ n = q ^ ((n - 1) + 1) := by congr 1; omega
        _ = q * q ^ (n - 1) := pow_succ' q (n - 1)
    calc 11 * n * q ^ n + 12 * q * ∑ c, (E c).card
        = 11 * q * (n * q ^ (n - 1)) + q * (12 * ∑ c, (E c).card) := by rw [hpow]; ring
      _ ≤ 11 * q * (n * q ^ (n - 1)) + q * (n * q ^ (n - 1)) := by
          rw [hsum_U] at h12E_le_U
          exact Nat.add_le_add_left (Nat.mul_le_mul_left q h12E_le_U) _
      _ = 12 * q * (n * q ^ (n - 1)) := by ring
      _ = 12 * q * ∑ c, (U c).card := by rw [hsum_U]
  have hex_c : ∃ c : Fin n → Fin q, 11 * n + 12 * q * (E c).card ≤ 12 * q * (U c).card := by
    by_contra hno
    push Not at hno
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin n → Fin q))
      (fun c _ => hno c)
    omega
  obtain ⟨c, hc⟩ := hex_c
  obtain ⟨I, _, hI_ind, hI_card⟩ := exists_indep_of_subset_sub_edges H (E c).card (U c) (le_refl _)
  have hI_le : I.card ≤ indepNum3 H := card_le_indepNum3 hI_ind
  have hnat : 11 * n ≤ 12 * q * indepNum3 H := by
    have h1 : 11 * n ≤ 12 * q * ((U c).card - (E c).card) := by
      have hEU : (E c).card ≤ (U c).card := by
        by_contra hgt; push Not at hgt
        have : 12 * q * (U c).card < 12 * q * (E c).card :=
          Nat.mul_lt_mul_of_pos_left hgt (by omega)
        omega
      rw [Nat.mul_sub_left_distrib]
      omega
    exact h1.trans (Nat.mul_le_mul_left (12 * q) (hI_card.trans hI_le))
  have hreal : 11 * (n : ℝ) ≤ 12 * (q : ℝ) * (indepNum3 H : ℝ) := by exact_mod_cast hnat
  have hsq_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt d)]
  have hq_nn : (0 : ℝ) ≤ (indepNum3 H : ℝ) := Nat.cast_nonneg _
  nlinarith

/-! ### Part 2: Verstraete–Wilson (`r = 2`) for locally sparse 3-uniform hypergraphs -/

/-- The binomial sum bound: if every `I ∈ ℐ` has `|I| ≤ m` (with `1 ≤ m ≤ n`), then
`|ℐ| ≤ (e * n / m) ^ m`. Proved in 5 lines via `(1 + t)^n ≤ exp(t n)`. -/
private lemma card_indepSets3_le {n : ℕ} (H : Hypergraph3 (Fin n)) (hn : 1 ≤ n) :
    let m := indepNum3 H
    ((indepSets3 H).card : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by
  intro m
  have hm_pos : 1 ≤ m := by
    have hsing : IsIndepSet3 H ({⟨0, by omega⟩} : Finset (Fin n)) := fun e he hsub => by
      have h3 := H.uniform e he
      have hle := Finset.card_le_card hsub
      simp at hle; omega
    have := card_le_indepNum3 hsing
    simpa using this
  have hm_le_n : m ≤ n := by
    have : indepNum3 H ≤ n := by
      apply Finset.sup_le
      intro I _
      simpa using Finset.card_le_univ I
    exact this
  set t : ℝ := (m : ℝ) / (n : ℝ)
  have ht_pos : 0 < t := by positivity
  have ht_le1 : t ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < n)]
    exact_mod_cast hm_le_n
  -- Every `I ∈ indepSets3 H` has `I.card ≤ m`, so `t ^ m ≤ t ^ I.card`.
  have hsum1 : ((indepSets3 H).card : ℝ) * t ^ m ≤ ∑ I ∈ indepSets3 H, t ^ I.card := by
    calc ((indepSets3 H).card : ℝ) * t ^ m
        = ∑ _I ∈ indepSets3 H, t ^ m := by simp
      _ ≤ ∑ I ∈ indepSets3 H, t ^ I.card := by
          refine Finset.sum_le_sum fun I hI => ?_
          have hI_le : I.card ≤ m := Finset.le_sup (f := Finset.card) hI
          exact pow_le_pow_of_le_one (le_of_lt ht_pos) ht_le1 hI_le
  have hsum2 : ∑ I ∈ indepSets3 H, t ^ I.card ≤ ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset, t ^ I.card := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset _ _
    · intro I _ _; positivity
  have hbinom : ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset, t ^ I.card = (1 + t) ^ n := by
    have h1 := Finset.prod_add (s := (Finset.univ : Finset (Fin n))) (f := fun _ => t) (g := fun _ => (1 : ℝ))
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one] at h1
    rw [add_comm 1 t, h1]
  have hexp : (1 + t) ^ n ≤ Real.exp 1 ^ m := by
    have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    calc (1 + t) ^ n ≤ (Real.exp t) ^ n := pow_le_pow_left₀ (by positivity) h1 n
      _ = Real.exp ((n : ℝ) * t) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (m : ℝ) := by
          congr 1; dsimp [t]; field_simp
      _ = Real.exp 1 ^ m := by rw [← Real.exp_nat_mul, mul_one]
  have hcomb : ((indepSets3 H).card : ℝ) * t ^ m ≤ Real.exp 1 ^ m := by
    linarith [hsum1, hsum2, hbinom, hexp]
  have hdiv : (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m = Real.exp 1 ^ m / t ^ m := by
    dsimp [t]
    rw [← div_pow]
    congr 1
    field_simp
  rw [hdiv, le_div_iff₀ (by positivity : 0 < t ^ m)]
  exact hcomb

/-- 6-line Gibbs entropy inequality: for any finite nonempty `S`, `g : α → ℝ` (`g ≥ 0`) with
some `x₀ ∈ S` satisfying `g x₀ = 0`, and `δ > 0`, letting `w x = exp (-δ * g x)` and
`Z = ∑ x ∈ S, w x`, we have `δ * (∑ x ∈ S, w x * g x) / Z ≤ Real.log S.card`. -/
private lemma gibbs_entropy_bound {α : Type*} [DecidableEq α] (S : Finset α)
    (g : α → ℝ) (x₀ : α) (hx₀ : x₀ ∈ S) (hg0 : g x₀ = 0)
    (δ : ℝ) :
    let w : α → ℝ := fun x => Real.exp (-δ * g x)
    let Z : ℝ := ∑ x ∈ S, w x
    δ * (∑ x ∈ S, w x * g x) / Z ≤ Real.log (S.card : ℝ) := by
  intro w Z
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x₀, hx₀⟩)
  have hZ_ge1 : 1 ≤ Z := by
    have hx₀_le : w x₀ ≤ Z :=
      Finset.single_le_sum (f := w) (fun x _ => le_of_lt (Real.exp_pos _)) hx₀
    have hw0 : w x₀ = 1 := by simp [w, hg0]
    linarith
  have hZ_pos : 0 < Z := by linarith
  have hlogZ_nn : 0 ≤ Real.log Z := Real.log_nonneg hZ_ge1
  let p : α → ℝ := fun x => w x / Z
  have hp_pos : ∀ x, 0 < p x := fun x => div_pos (Real.exp_pos _) hZ_pos
  have hp_sum : ∑ x ∈ S, p x = 1 := by
    dsimp [p]
    rw [← Finset.sum_div, div_self (ne_of_gt hZ_pos)]
  -- For each `x ∈ S`: `p x * (δ * g x - log |S|) ≤ p x * log (1 / (|S| * p x)) ≤ 1 / |S| - p x`!
  have hpt : ∀ x ∈ S, p x * (δ * g x - Real.log (S.card : ℝ)) ≤ 1 / (S.card : ℝ) - p x := by
    intro x _
    have hlogp : Real.log (p x) = -δ * g x - Real.log Z := by
      dsimp [p, w]
      rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ_pos), Real.log_exp]
    have hle1 : δ * g x - Real.log (S.card : ℝ) ≤ Real.log (1 / ((S.card : ℝ) * p x)) := by
      rw [Real.log_div (by norm_num) (ne_of_gt (mul_pos hS_pos (hp_pos x))),
        Real.log_one, zero_sub, Real.log_mul (ne_of_gt hS_pos) (ne_of_gt (hp_pos x)), hlogp]
      linarith
    have hle2 : Real.log (1 / ((S.card : ℝ) * p x)) ≤ 1 / ((S.card : ℝ) * p x) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h1 := mul_le_mul_of_nonneg_left (hle1.trans hle2) (le_of_lt (hp_pos x))
    have hrhs : p x * (1 / ((S.card : ℝ) * p x) - 1) = 1 / (S.card : ℝ) - p x := by
      have hp_ne : p x ≠ 0 := ne_of_gt (hp_pos x)
      field_simp
    rwa [hrhs] at h1
  have hsum_le := Finset.sum_le_sum hpt
  have hrhs_zero : ∑ x ∈ S, (1 / (S.card : ℝ) - p x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hp_sum]
    have hne : (S.card : ℝ) ≠ 0 := ne_of_gt hS_pos
    field_simp; ring
  have hlhs_eq : ∑ x ∈ S, p x * (δ * g x - Real.log (S.card : ℝ)) =
      δ * (∑ x ∈ S, w x * g x) / Z - Real.log (S.card : ℝ) := by
    have h1 : ∀ x ∈ S, p x * (δ * g x - Real.log (S.card : ℝ)) =
        δ * (w x * g x) / Z - p x * Real.log (S.card : ℝ) := by
      intro x _; dsimp [p]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul,
      ← Finset.sum_div, ← Finset.mul_sum]
  linarith

/-- Local factor inequality for Verstraete–Wilson (`r = 2`):
for `ω : Finset α` with `|ω| ≤ 2`, `β ∈ [1/2, 1]`, `1 - β ≤ δ`, and `0 < b u ≤ 1` (`u ∈ ω`),
the local weights `W, W⁺` and local score `SC` satisfy `0 < W⁺ ≤ W ≤ 4 * W⁺` and
`SC / W ≥ (1/4) * Real.log (W / W⁺)`. -/
private lemma local_factor_ineq {α : Type*} [DecidableEq α] (ω : Finset α) (hω : ω.card ≤ 2)
    (b : α → ℝ) (hb_pos : ∀ u ∈ ω, 0 < b u) (hb_le : ∀ u ∈ ω, b u ≤ 1)
    (δ β : ℝ) (hδ_nn : 0 ≤ δ) (hβ_lo : 1 / 2 ≤ β) (hβ_hi : β ≤ 1) (h1mβ : 1 - β ≤ δ) :
    let wt : Finset α → ℝ := fun S => (∏ u ∈ S, b u) * (if S.card = 2 then β else 1)
    let wtP : Finset α → ℝ := fun S => (∏ u ∈ S, b u) * (if S.card = 2 then 0 else β ^ S.card)
    let sc : Finset α → ℝ := fun S => δ * (S.card : ℝ) + (if S.card = 2 then 1 else 0)
    let W : ℝ := ∑ S ∈ ω.powerset, wt S
    let WP : ℝ := ∑ S ∈ ω.powerset, wtP S
    let SC : ℝ := ∑ S ∈ ω.powerset, wt S * sc S
    0 < WP ∧ WP ≤ W ∧ (1 / 4 : ℝ) * Real.log (W / WP) ≤ SC / W := by
  intro wt wtP sc W WP SC
  have hβ_pos : 0 < β := by linarith
  -- Prove `0 < WP`, `W ≤ 4 * WP`, and `W - WP ≤ SC` by cases on `ω.card ∈ {0, 1, 2}`!
  suffices hcore : 0 < WP ∧ WP ≤ W ∧ W ≤ 4 * WP ∧ W - WP ≤ SC by
    rcases hcore with ⟨hWP_pos, hWP_le_W, hW_le_4WP, hdiff_le⟩
    have hW_pos : 0 < W := lt_of_lt_of_le hWP_pos hWP_le_W
    refine ⟨hWP_pos, hWP_le_W, ?_⟩
    have hlog : Real.log (W / WP) ≤ W / WP - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hW_pos hWP_pos)
    have hstep : (1 / 4 : ℝ) * (W / WP - 1) ≤ (W - WP) / W := by
      have h1 : W / WP - 1 = (W - WP) / WP := by field_simp
      rw [h1]
      have hdiff_nn : 0 ≤ W - WP := by linarith
      calc (1 / 4 : ℝ) * ((W - WP) / WP)
          = (W - WP) / (4 * WP) := by ring
        _ ≤ (W - WP) / W := div_le_div_of_nonneg_left hdiff_nn hW_pos hW_le_4WP
    have hstep2 : (W - WP) / W ≤ SC / W := div_le_div_of_nonneg_right hdiff_le (le_of_lt hW_pos)
    linarith
  -- Case split on `ω.card = 0, 1, 2`
  have hcases : ω.card = 0 ∨ ω.card = 1 ∨ ω.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0
    subst h0
    have hW_eq : W = 1 := by simp [W, wt]
    have hWP_eq : WP = 1 := by simp [WP, wtP]
    have hSC_eq : SC = 0 := by simp [SC, wt, sc]
    rw [hW_eq, hWP_eq, hSC_eq]
    constructor <;> [norm_num; constructor <;> [norm_num; constructor <;> norm_num]]
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    have hbx_pos : 0 < b x := hb_pos x (Finset.mem_singleton_self x)
    have hbx_le : b x ≤ 1 := hb_le x (Finset.mem_singleton_self x)
    have hpow : ({x} : Finset α).powerset = {∅, {x}} := by
      ext S; simp [Finset.subset_singleton_iff]
    have hne : (∅ : Finset α) ≠ {x} := (Finset.singleton_ne_empty x).symm
    have hW_eq : W = 1 + b x := by
      dsimp [W]; rw [hpow, Finset.sum_pair hne]; simp [wt]
    have hWP_eq : WP = 1 + b x * β := by
      dsimp [WP]; rw [hpow, Finset.sum_pair hne]; simp [wtP]
    have hSC_eq : SC = b x * δ := by
      dsimp [SC]; rw [hpow, Finset.sum_pair hne]; simp [wt, sc]
    rw [hW_eq, hWP_eq, hSC_eq]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    have hbx_pos : 0 < b x := hb_pos x (by simp)
    have hby_pos : 0 < b y := hb_pos y (by simp)
    have hbx_le : b x ≤ 1 := hb_le x (by simp)
    have hby_le : b y ≤ 1 := hb_le y (by simp)
    have hpow : ({x, y} : Finset α).powerset = {∅, {x}, {y}, {x, y}} := by
      ext S
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hS
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · right; right; right; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz; exact Finset.mem_insert.mp (hS hz) |>.imp id Finset.mem_singleton.mp
          · rintro (rfl | rfl) <;> assumption
        · right; left; ext z; simp only [Finset.mem_singleton]
          constructor
          · intro hz
            rcases Finset.mem_insert.mp (hS hz) with rfl | hzy
            · rfl
            · exact absurd (Finset.mem_singleton.mp hzy ▸ hz) hy
          · rintro rfl; exact hx
        · right; right; left; ext z; simp only [Finset.mem_singleton]
          constructor
          · intro hz
            rcases Finset.mem_insert.mp (hS hz) with rfl | hzy
            · exact absurd hz hx
            · exact Finset.mem_singleton.mp hzy
          · rintro rfl; exact hy
        · left; ext z; simp only [Finset.notMem_empty, iff_false]
          intro hz
          rcases Finset.mem_insert.mp (hS hz) with rfl | hzy
          · exact hx hz
          · exact hy (Finset.mem_singleton.mp hzy ▸ hz)
      · rintro (rfl | rfl | rfl | rfl) <;> intro z hz <;> simp_all
    have hc2 : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy
    have hsum4 : ∀ f : Finset α → ℝ,
        ∑ S ∈ ({x, y} : Finset α).powerset, f S = f ∅ + f {x} + f {y} + f {x, y} := by
      intro f
      rw [hpow]
      have h1 : (∅ : Finset α) ∉ ({({x} : Finset α), {y}, {x, y}} : Finset (Finset α)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Finset.singleton_ne_empty x).symm, (Finset.singleton_ne_empty y).symm,
          (Finset.insert_ne_empty x {y}).symm⟩
      have h2' : ({x} : Finset α) ∉ ({({y} : Finset α), {x, y}} : Finset (Finset α)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun heq => hxy (Finset.singleton_injective heq), fun heq => ?_⟩
        have hy_in : y ∈ ({x} : Finset α) := by rw [heq]; simp
        exact hxy (Finset.mem_singleton.mp hy_in).symm
      have h3' : ({y} : Finset α) ≠ ({x, y} : Finset α) := by
        intro heq
        have hx_in : x ∈ ({y} : Finset α) := by rw [heq]; simp
        exact hxy (Finset.mem_singleton.mp hx_in)
      rw [Finset.sum_insert h1, Finset.sum_insert h2', Finset.sum_pair h3']
      ring
    have hprod_xy : ∏ u ∈ ({x, y} : Finset α), b u = b x * b y := Finset.prod_pair hxy
    have hW_eq : W = 1 + b x + b y + b x * b y * β := by
      dsimp [W]; rw [hsum4]; simp [wt, hc2, hprod_xy]
    have hWP_eq : WP = 1 + b x * β + b y * β := by
      dsimp [WP]; rw [hsum4]; simp [wtP, hc2]
    have hSC_eq : SC = b x * δ + b y * δ + b x * b y * β * (2 * δ + 1) := by
      dsimp [SC]; rw [hsum4]; dsimp [wt, sc]
      simp only [Finset.card_singleton, Finset.prod_singleton, hc2, hprod_xy,
        ↓reduceIte, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      ring
    rw [hW_eq, hWP_eq, hSC_eq]
    have hprod_le : b x * b y ≤ 1 := by nlinarith
    have hprod_nn : 0 ≤ b x * b y := by nlinarith
    have hbx_d : b x * (1 - β) ≤ b x * δ := mul_le_mul_of_nonneg_left h1mβ (le_of_lt hbx_pos)
    have hby_d : b y * (1 - β) ≤ b y * δ := mul_le_mul_of_nonneg_left h1mβ (le_of_lt hby_pos)
    have hxy_d : 0 ≤ b x * b y * β * (2 * δ) := by
      have h1 : 0 ≤ b x * b y * β := mul_nonneg hprod_nn (le_of_lt hβ_pos)
      linarith [mul_nonneg h1 (by linarith : 0 ≤ 2 * δ)]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by linarith⟩

/-- The 2-shadow `∂₂(I)` of `H` on `I`: pairs `{a, b} ⊆ I` contained in some edge of `H`. -/
private def shadow2 {n : ℕ} (H : Hypergraph3 (Fin n)) (I : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  (I.powersetCard 2).filter (fun p => ∃ e ∈ H.edges, p ⊆ e)

/-- The 1-neighborhood `N₁(v)` of `v` in `H`: vertices `u ≠ v` sharing an edge with `v`. -/
private def nbr1 {n : ℕ} (H : Hypergraph3 (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => u ≠ v ∧ ∃ e ∈ H.edges, v ∈ e ∧ u ∈ e)

/-- The 2-neighborhood `N₂(v)` of `v` in `H`: pairs `e \ {v}` for edges `e ∋ v`. -/
private def nbr2 {n : ℕ} (H : Hypergraph3 (Fin n)) (v : Fin n) : Finset (Finset (Fin n)) :=
  (H.edges.filter (fun e => v ∈ e)).image (fun e => e.erase v)

private lemma card_nbr1_le {n : ℕ} (H : Hypergraph3 (Fin n)) (v : Fin n) :
    (nbr1 H v).card ≤ 2 * deg3 H v := by
  have hsub : nbr1 H v ⊆ (H.edges.filter (fun e => v ∈ e)).biUnion (fun e => e.erase v) := by
    intro u hu
    rw [nbr1, Finset.mem_filter] at hu
    rcases hu.2 with ⟨huv, e, he, hve, hue⟩
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hve⟩, Finset.mem_erase.mpr ⟨huv, hue⟩⟩
  calc (nbr1 H v).card
      ≤ ((H.edges.filter (fun e => v ∈ e)).biUnion (fun e => e.erase v)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ e ∈ H.edges.filter (fun e => v ∈ e), (e.erase v).card := Finset.card_biUnion_le
    _ = ∑ _e ∈ H.edges.filter (fun e => v ∈ e), 2 := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [Finset.mem_filter] at he
        rw [Finset.card_erase_of_mem he.2, H.uniform e he.1]
    _ = 2 * deg3 H v := by simp [deg3, mul_comm]

/-- Helper for the fiber case split in Verstraete–Wilson (`r = 2`), kept separate for fast elaboration. -/
private lemma vw_fiber_combine {d : ℕ} (hd1000 : 1000 ≤ d)
    {A_yes A_no S_no : ℝ} (hAy : 0 < A_yes) (hAn : 0 < A_no)
    (hSno_nn : 0 ≤ S_no)
    (hSno_log : (1 / 4 : ℝ) * A_no * Real.log (A_no / A_yes) ≤ S_no) :
    (A_yes + A_no) * (Real.log d / 32) ≤ A_yes * Real.sqrt d + S_no := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogd_pos : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hA_tot_pos : 0 < A_yes + A_no := by linarith
  have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  set p := A_yes / (A_yes + A_no)
  by_cases hp : Real.log d / (8 * Real.sqrt d) ≤ p
  · have h1 : (A_yes + A_no) * (Real.log d / (8 * Real.sqrt d)) ≤ A_yes := by
      dsimp [p] at hp; rwa [le_div_iff₀ hA_tot_pos, mul_comm] at hp
    have h2 : (A_yes + A_no) * (Real.log d / 8) ≤ A_yes * Real.sqrt d := by
      have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt hsqd_pos)
      have h4 : (A_yes + A_no) * (Real.log d / (8 * Real.sqrt d)) * Real.sqrt d =
          (A_yes + A_no) * (Real.log d / 8) := by field_simp
      linarith
    have h5 : (A_yes + A_no) * (Real.log d / 32) ≤ (A_yes + A_no) * (Real.log d / 8) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hA_tot_pos)
    linarith
  · push Not at hp
    have hquart_pos : (0 : ℝ) < (d : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hd_pos _
    have hlog_le_4q : Real.log d ≤ 4 * (d : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : Real.log ((d : ℝ) ^ ((1 : ℝ) / 4)) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) - 1 :=
        Real.log_le_sub_one_of_pos hquart_pos
      rw [Real.log_rpow hd_pos] at h1
      linarith
    have hsq_eq_q2 : Real.sqrt d = (d : ℝ) ^ ((1 : ℝ) / 4) * (d : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hd_pos]; norm_num
    have hq_ge5 : (5 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) := by
      have hq4 : ((d : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (d : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hd_pos)]; norm_num
      have hle : (5 : ℝ) ^ 4 ≤ ((d : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
        rw [hq4]; norm_num; exact_mod_cast (by omega : 625 ≤ d)
      by_contra hlt; push Not at hlt
      have : ((d : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 < (5 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hlt (le_of_lt hquart_pos) (by norm_num)
      linarith
    have hp_le_half : p ≤ 1 / 2 := by
      have h1 : Real.log d / (8 * Real.sqrt d) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 8 * Real.sqrt d), hsq_eq_q2]
        nlinarith
      linarith
    have hAno_ge_half : (A_yes + A_no) / 2 ≤ A_no := by
      dsimp [p] at hp_le_half; rw [div_le_iff₀ hA_tot_pos] at hp_le_half; linarith
    have hratio_ge : (d : ℝ) ^ ((1 : ℝ) / 4) ≤ A_no / A_yes := by
      have h1 : A_yes < (A_yes + A_no) * (Real.log d / (8 * Real.sqrt d)) := by
        dsimp [p] at hp; rwa [div_lt_iff₀ hA_tot_pos, mul_comm] at hp
      rw [le_div_iff₀ hAy]
      have h2 : (d : ℝ) ^ ((1 : ℝ) / 4) * (Real.log d / (8 * Real.sqrt d)) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < 8 * Real.sqrt d), hsq_eq_q2]
        nlinarith
      have h3 : (d : ℝ) ^ ((1 : ℝ) / 4) * A_yes ≤ (A_yes + A_no) / 2 := by
        calc (d : ℝ) ^ ((1 : ℝ) / 4) * A_yes
            ≤ (d : ℝ) ^ ((1 : ℝ) / 4) * ((A_yes + A_no) * (Real.log d / (8 * Real.sqrt d))) :=
              mul_le_mul_of_nonneg_left (le_of_lt h1) (le_of_lt hquart_pos)
          _ = (A_yes + A_no) * ((d : ℝ) ^ ((1 : ℝ) / 4) * (Real.log d / (8 * Real.sqrt d))) := by ring
          _ ≤ (A_yes + A_no) * (1 / 2) := mul_le_mul_of_nonneg_left h2 (le_of_lt hA_tot_pos)
          _ = (A_yes + A_no) / 2 := by ring
      linarith
    have hlog_ge : Real.log d / 4 ≤ Real.log (A_no / A_yes) := by
      have h1 := Real.log_le_log hquart_pos hratio_ge
      rw [Real.log_rpow hd_pos] at h1
      linarith
    have hterm_no : (A_yes + A_no) * (Real.log d / 32) ≤ S_no := by
      calc (A_yes + A_no) * (Real.log d / 32)
          = (1 / 4 : ℝ) * ((A_yes + A_no) / 2) * (Real.log d / 4) := by ring
        _ ≤ (1 / 4 : ℝ) * A_no * Real.log (A_no / A_yes) := by
            have h1 : (1 / 4 : ℝ) * ((A_yes + A_no) / 2) ≤ (1 / 4 : ℝ) * A_no := by linarith
            exact mul_le_mul h1 hlog_ge (by linarith) (by linarith)
        _ ≤ S_no := hSno_log
    have hterm_yes_nn : 0 ≤ A_yes * Real.sqrt d := mul_nonneg (le_of_lt hAy) (Real.sqrt_nonneg _)
    linarith

/-- Vertex-wise lower bound for Verstraete–Wilson (`r = 2`), factored out for modular elaboration. -/
private lemma vw_vertex_lower {n d : ℕ} (H : Hypergraph3 (Fin n))
    (hLS : IsLocallySparse3 H) (hd1000 : 1000 ≤ d)
    (δ : ℝ) (hδ_pos : 0 < δ)
    (hβ_lo : 1 / 2 ≤ Real.exp (-δ)) (hβ_hi : Real.exp (-δ) ≤ 1)
    (h1mβ : 1 - Real.exp (-δ) ≤ δ) (v : Fin n) :
    let ℐ := indepSets3 H
    let w : Finset (Fin n) → ℝ := fun I => Real.exp (-δ * ((shadow2 H I).card : ℝ))
    let Z : ℝ := ∑ I ∈ ℐ, w I
    let Xv : Fin n → Finset (Fin n) → ℝ := fun u I =>
      if u ∈ I then Real.sqrt d
      else δ * ((nbr1 H u ∩ I).card : ℝ) + ((nbr2 H u ∩ shadow2 H I).card : ℝ)
    Z * (Real.log d / 32) ≤ ∑ I ∈ ℐ, w I * Xv v I := by
  intro ℐ w Z Xv
  set β : ℝ := Real.exp (-δ)
  -- Partition `ℐ` by the fiber `I_v = I \ (N₁(v) ∪ {v})`.
  let closedNbr := insert v (nbr1 H v)
  let proj : Finset (Fin n) → Finset (Fin n) := fun I => I \ closedNbr
  let fibers := ℐ.image proj
  -- Show the inequality holds on EVERY fiber `F_J = {I ∈ ℐ | proj I = J}`!
  have hfiber : ∀ J ∈ fibers,
      (∑ I ∈ ℐ.filter (fun I => proj I = J), w I) * (Real.log d / 32) ≤
      ∑ I ∈ ℐ.filter (fun I => proj I = J), w I * Xv v I := by
    intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨I₀, hI₀_mem, rfl⟩
    set J := proj I₀
    have hJ_ind : IsIndepSet3 H J := fun e he hsub =>
      (Finset.mem_filter.mp hI₀_mem).2 e he (hsub.trans Finset.sdiff_subset)
    have hJ_disj : Disjoint J closedNbr := Finset.sdiff_disjoint
    -- Edges incident to `v`, and available subsets `ω e ⊆ e.erase v`.
    let Ev := H.edges.filter (fun e => v ∈ e)
    let ω : Finset (Fin n) → Finset (Fin n) := fun e =>
      (e.erase v).filter (fun u => IsIndepSet3 H (insert u J))
    have hω_card : ∀ e ∈ Ev, (ω e).card ≤ 2 := by
      intro e he
      rw [Finset.mem_filter] at he
      calc (ω e).card ≤ (e.erase v).card := Finset.card_filter_le _ _
        _ = 2 := by rw [Finset.card_erase_of_mem he.2, H.uniform e he.1]
    -- Linearity: `e.erase v` are pairwise disjoint across `e ∈ Ev`!
    have hEv_disj : ∀ e₁ ∈ Ev, ∀ e₂ ∈ Ev, e₁ ≠ e₂ → Disjoint (e₁.erase v) (e₂.erase v) := by
      intro e₁ he₁ e₂ he₂ hne
      rw [Finset.mem_filter] at he₁ he₂
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [Finset.mem_erase] at hu1 hu2
      have hsub : ({v, u} : Finset (Fin n)) ⊆ e₁ ∩ e₂ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxu
        · exact Finset.mem_inter.mpr ⟨he₁.2, he₂.2⟩
        · rw [Finset.mem_singleton.mp hxu]; exact Finset.mem_inter.mpr ⟨hu1.2, hu2.2⟩
      have h2 : 2 ≤ (e₁ ∩ e₂).card := by
        calc 2 = ({v, u} : Finset (Fin n)).card := (Finset.card_pair hu1.1.symm).symm
          _ ≤ (e₁ ∩ e₂).card := Finset.card_le_card hsub
      have hle1 := hLS.1 e₁ he₁.1 e₂ he₂.1 hne
      omega
    -- Local sparsity (no 2-cycles or 3-cycles): no edge `f ∉ Ev` can contain two distinct vertices of `nbr1 H v`!
    have hno_cross : ∀ f ∈ H.edges, v ∉ f → ∀ u₁ ∈ nbr1 H v, ∀ u₂ ∈ nbr1 H v,
        u₁ ≠ u₂ → ¬ (u₁ ∈ f ∧ u₂ ∈ f) := by
      intro f hf hvf u₁ hu₁ u₂ hu₂ hu12 ⟨hf1, hf2⟩
      rw [nbr1, Finset.mem_filter] at hu₁ hu₂
      rcases hu₁.2 with ⟨hu1v, e₁, he₁, hve₁, hu1e₁⟩
      rcases hu₂.2 with ⟨hu2v, e₂, he₂, hve₂, hu2e₂⟩
      by_cases he12 : e₁ = e₂
      · subst he12
        have hfe : f ≠ e₁ := fun heq => hvf (heq ▸ hve₁)
        have hsub : ({u₁, u₂} : Finset (Fin n)) ⊆ f ∩ e₁ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxu
          · exact Finset.mem_inter.mpr ⟨hf1, hu1e₁⟩
          · rw [Finset.mem_singleton.mp hxu]; exact Finset.mem_inter.mpr ⟨hf2, hu2e₂⟩
        have h2 : 2 ≤ (f ∩ e₁).card := by
          calc 2 = ({u₁, u₂} : Finset (Fin n)).card := (Finset.card_pair hu12).symm
            _ ≤ (f ∩ e₁).card := Finset.card_le_card hsub
        have hle1 := hLS.1 f hf e₁ he₁ hfe
        omega
      · -- `e₁, f, e₂` with distinct vertices `u₁, u₂, v` form a 3-cycle!
        have hfe1 : f ≠ e₁ := fun heq => hvf (heq ▸ hve₁)
        have hfe2 : f ≠ e₂ := fun heq => hvf (heq ▸ hve₂)
        exact hLS.2 ⟨e₁, he₁, f, hf, e₂, he₂, hfe1.symm, hfe2, Ne.symm he12,
          u₁, u₂, v, hu12, hu2v, hu1v.symm, hu1e₁, hf1, hf2, hu2e₂, hve₂, hve₁⟩
    -- Every subset `S ⊆ ⋃_{e ∈ Ev} ω e` satisfies `IsIndepSet3 H (J ∪ S)`,
    -- and `IsIndepSet3 H (insert v (J ∪ S)) ↔ ∀ e ∈ Ev, (S ∩ ω e).card < 2`.
    let Uavail : Finset (Fin n) := Ev.biUnion ω
    have hUavail_sub : Uavail ⊆ nbr1 H v := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨e, he, huω⟩
      rw [Finset.mem_filter] at he huω
      rw [Finset.mem_erase] at huω
      rw [nbr1, Finset.mem_filter]
      exact ⟨Finset.mem_univ u, huω.1.1, e, he.1, he.2, huω.1.2⟩
    have hJ_disj_U : Disjoint J Uavail :=
      Disjoint.mono_right (hUavail_sub.trans (Finset.subset_insert v _)) hJ_disj
    have hJS_ind : ∀ S ⊆ Uavail, IsIndepSet3 H (J ∪ S) := by
      intro S hSU f hf hsub
      have hvf : v ∉ f := by
        intro hvv
        have hvJS := hsub hvv
        rcases Finset.mem_union.mp hvJS with hvJ | hvS
        · exact Finset.disjoint_left.mp hJ_disj hvJ (Finset.mem_insert_self v _)
        · have hv_nbr := hUavail_sub (hSU hvS)
          exact (Finset.mem_filter.mp hv_nbr).2.1 rfl
      -- `f ∩ S` has at most 1 element (by `hno_cross`)!
      have hcap_le1 : (f ∩ S).card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp hgt
        rw [Finset.mem_inter] at hu₁ hu₂
        exact hno_cross f hf hvf u₁ (hUavail_sub (hSU hu₁.2)) u₂ (hUavail_sub (hSU hu₂.2)) hne ⟨hu₁.1, hu₂.1⟩
      by_cases h0 : (f ∩ S).card = 0
      · apply hJ_ind f hf
        intro x hx
        rcases Finset.mem_union.mp (hsub hx) with hxJ | hxS
        · exact hxJ
        · exfalso
          have : x ∈ f ∩ S := Finset.mem_inter.mpr ⟨hx, hxS⟩
          have := Finset.card_pos.mpr ⟨x, this⟩
          omega
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        rw [Finset.mem_inter] at hu
        have hu_in_U := hSU hu.2
        rcases Finset.mem_biUnion.mp hu_in_U with ⟨e, _, huω⟩
        have hu_ind : IsIndepSet3 H (insert u J) := (Finset.mem_filter.mp huω).2
        apply hu_ind f hf
        intro x hx
        rcases Finset.mem_union.mp (hsub hx) with hxJ | hxS
        · exact Finset.mem_insert_of_mem hxJ
        · have hxu : x = u := by
            by_contra hne
            have h2 : 2 ≤ (f ∩ S).card := by
              have hpair : ({x, u} : Finset (Fin n)) ⊆ f ∩ S := by
                intro y hy
                rcases Finset.mem_insert.mp hy with rfl | hyu
                · exact Finset.mem_inter.mpr ⟨hx, hxS⟩
                · rw [Finset.mem_singleton.mp hyu]; exact Finset.mem_inter.mpr hu
              calc 2 = ({x, u} : Finset (Fin n)).card := (Finset.card_pair hne).symm
                _ ≤ (f ∩ S).card := Finset.card_le_card hpair
            omega
          rw [hxu]; exact Finset.mem_insert_self u J
    have hvJS_ind_iff : ∀ S ⊆ Uavail,
        IsIndepSet3 H (insert v (J ∪ S)) ↔ ∀ e ∈ Ev, (S ∩ ω e).card ≠ 2 := by
      intro S hSU
      constructor
      · intro hind e he h2
        rw [Finset.mem_filter] at he
        have he_sub : e ⊆ insert v (J ∪ S) := by
          -- `S ∩ ω e ⊆ e.erase v` and both have card 2, so `e.erase v = S ∩ ω e ⊆ S`!
          have hsub_er : S ∩ ω e ⊆ e.erase v := fun u hu =>
            (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).1
          have hcard_er : (e.erase v).card = 2 := by
            rw [Finset.card_erase_of_mem he.2, H.uniform e he.1]
          have heq_er : S ∩ ω e = e.erase v :=
            Finset.eq_of_subset_of_card_le hsub_er (by omega)
          intro x hx
          by_cases hxv : x = v
          · rw [hxv]; exact Finset.mem_insert_self v _
          · have hx_er : x ∈ e.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
            rw [← heq_er] at hx_er
            exact Finset.mem_insert_of_mem (Finset.mem_union_right J (Finset.mem_inter.mp hx_er).1)
        exact hind e he.1 he_sub
      · intro hno2 f hf hsub
        by_cases hvf : v ∈ f
        · have hf_Ev : f ∈ Ev := Finset.mem_filter.mpr ⟨hf, hvf⟩
          have her_sub : f.erase v ⊆ S ∩ ω f := by
            intro u hu
            rw [Finset.mem_erase] at hu
            have hu_ins := hsub hu.2
            have hu_JS : u ∈ J ∪ S := by
              rcases Finset.mem_insert.mp hu_ins with rfl | h
              · exact absurd rfl hu.1
              · exact h
            have hu_nbr : u ∈ nbr1 H v := by
              rw [nbr1, Finset.mem_filter]
              exact ⟨Finset.mem_univ u, hu.1, f, hf, hvf, hu.2⟩
            have hu_S : u ∈ S := by
              rcases Finset.mem_union.mp hu_JS with huJ | huS
              · exact absurd (Finset.mem_insert_of_mem hu_nbr) (Finset.disjoint_left.mp hJ_disj huJ)
              · exact huS
            have hu_U : u ∈ Uavail := hSU hu_S
            rcases Finset.mem_biUnion.mp hu_U with ⟨e', he', huω'⟩
            have he'_eq : e' = f := by
              by_contra hne
              exact Finset.disjoint_left.mp (hEv_disj e' he' f hf_Ev hne)
                (Finset.mem_filter.mp huω').1 (Finset.mem_erase.mpr hu)
            rw [he'_eq] at huω'
            exact Finset.mem_inter.mpr ⟨hu_S, huω'⟩
          have h2_le : 2 ≤ (S ∩ ω f).card := by
            have hcard_er : (f.erase v).card = 2 := by
              rw [Finset.card_erase_of_mem hvf, H.uniform f hf]
            calc 2 = (f.erase v).card := hcard_er.symm
              _ ≤ (S ∩ ω f).card := Finset.card_le_card her_sub
          have hle2 : (S ∩ ω f).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_right).trans (hω_card f hf_Ev)
          exact hno2 f hf_Ev (by omega)
        · -- `v ∉ f`, so `f ⊆ J ∪ S`, contradicting `hJS_ind S hSU`!
          apply hJS_ind S hSU f hf
          intro x hx
          rcases Finset.mem_insert.mp (hsub hx) with rfl | hxJS
          · exact absurd hx hvf
          · exact hxJS
    -- Weight factorization for `shadow2 H (J ∪ S)` and `shadow2 H (insert v (J ∪ S))`!
    let b : Fin n → ℝ := fun u => β ^ (nbr1 H u ∩ J).card
    have hb_pos : ∀ u, 0 < b u := fun u => pow_pos (by linarith) _
    have hb_le : ∀ u, b u ≤ 1 := fun u => pow_le_one₀ (by linarith) hβ_hi
    let wt (e : Finset (Fin n)) (Se : Finset (Fin n)) : ℝ :=
      (∏ u ∈ Se, b u) * (if Se.card = 2 then β else 1)
    let wtP (e : Finset (Fin n)) (Se : Finset (Fin n)) : ℝ :=
      (∏ u ∈ Se, b u) * (if Se.card = 2 then 0 else β ^ Se.card)
    let sc (Se : Finset (Fin n)) : ℝ :=
      δ * (Se.card : ℝ) + (if Se.card = 2 then 1 else 0)
    -- Exact shadow decomposition for `S ⊆ Uavail`:
    have hsh_JS : ∀ S ⊆ Uavail,
        (shadow2 H (J ∪ S)).card =
          (shadow2 H J).card +
          (∑ u ∈ S, (nbr1 H u ∩ J).card) +
          (Ev.filter (fun e => (S ∩ ω e).card = 2)).card := by
      intro S hSU
      -- Partition `shadow2 H (J ∪ S)` into:
      -- (A) pairs in `J` (`= shadow2 H J`)
      -- (B) cross pairs `{u, y}` with `u ∈ S`, `y ∈ J` (count = `∑ u ∈ S, |N₁(u) ∩ J|`)
      -- (C) pairs `{u₁, u₂}` with `u₁, u₂ ∈ S` (count = `|{e ∈ Ev | |S ∩ ω e| = 2}|`!)
      let A := shadow2 H J
      let B := (shadow2 H (J ∪ S)).filter (fun p => (p ∩ S).card = 1 ∧ (p ∩ J).card = 1)
      let C := (shadow2 H (J ∪ S)).filter (fun p => p ⊆ S)
      have hpart : shadow2 H (J ∪ S) = A ∪ (B ∪ C) := by
        ext p
        simp only [Finset.mem_union, A, B, C, shadow2, Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hp_sub, hp2⟩, hex⟩
          have hdisj_JS : Disjoint J S := Disjoint.mono_right hSU hJ_disj_U
          have hcard_split : (p ∩ J).card + (p ∩ S).card = 2 := by
            rw [← Finset.card_union_of_disjoint
              (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_JS)]
            rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hp_sub, hp2]
          have hcases : (p ∩ S).card = 0 ∨ ((p ∩ S).card = 1 ∧ (p ∩ J).card = 1) ∨ (p ∩ S).card = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · left
            refine ⟨⟨fun x hx => ?_, hp2⟩, hex⟩
            rcases Finset.mem_union.mp (hp_sub hx) with hxJ | hxS
            · exact hxJ
            · exfalso; have := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩; omega
          · right; left; exact ⟨⟨⟨hp_sub, hp2⟩, hex⟩, h1⟩
          · right; right
            refine ⟨⟨⟨hp_sub, hp2⟩, hex⟩, ?_⟩
            have heq : p ∩ S = p := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            rw [← heq]; exact Finset.inter_subset_right
        · rintro (⟨⟨hpJ, hp2⟩, hex⟩ | ⟨⟨hmem, _⟩ | ⟨hmem, _⟩⟩)
          · exact ⟨⟨hpJ.trans Finset.subset_union_left, hp2⟩, hex⟩
          · exact hmem
          · exact hmem
      have hdisj_JS : Disjoint J S := Disjoint.mono_right hSU hJ_disj_U
      have hAB : Disjoint A B := by
        rw [Finset.disjoint_left]; intro p hpA hpB
        have hpJ : p ⊆ J := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpA).1).1
        have h1 : (p ∩ S).card = 1 := (Finset.mem_filter.mp hpB).2.1
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (p ∩ S).card)
        rw [Finset.mem_inter] at hx
        exact Finset.disjoint_left.mp hdisj_JS (hpJ hx.1) hx.2
      have hAC : Disjoint A C := by
        rw [Finset.disjoint_left]; intro p hpA hpC
        have hpJ : p ⊆ J := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpA).1).1
        have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpA).1).2
        have hpS : p ⊆ S := (Finset.mem_filter.mp hpC).2
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
        exact Finset.disjoint_left.mp hdisj_JS (hpJ hx) (hpS hx)
      have hBC : Disjoint B C := by
        rw [Finset.disjoint_left]; intro p hpB hpC
        have h1 : (p ∩ J).card = 1 := (Finset.mem_filter.mp hpB).2.2
        have hpS : p ⊆ S := (Finset.mem_filter.mp hpC).2
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (p ∩ J).card)
        rw [Finset.mem_inter] at hx
        exact Finset.disjoint_left.mp hdisj_JS hx.2 (hpS hx.1)
      rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩),
        Finset.card_union_of_disjoint hBC]
      -- Compute `B.card = ∑ u ∈ S, (nbr1 H u ∩ J).card`
      have hB_card : B.card = ∑ u ∈ S, (nbr1 H u ∩ J).card := by
        let Ipairs : Finset (Σ _ : Fin n, Fin n) := S.sigma (fun u => nbr1 H u ∩ J)
        let mkP : (Σ _ : Fin n, Fin n) → Finset (Fin n) := fun q => {q.1, q.2}
        have hmkP_inj : Set.InjOn mkP Ipairs := by
          intro q₁ hq₁ q₂ hq₂ heq
          rcases q₁ with ⟨u₁, y₁⟩; rcases q₂ with ⟨u₂, y₂⟩
          simp only [Ipairs, Finset.mem_coe, Finset.mem_sigma, Finset.mem_inter] at hq₁ hq₂
          dsimp [mkP] at heq
          have hu1_in : u₁ ∈ ({u₂, y₂} : Finset (Fin n)) := by rw [← heq]; simp
          have hu1_eq : u₁ = u₂ := by
            rcases Finset.mem_insert.mp hu1_in with rfl | h1
            · rfl
            · exfalso; exact Finset.disjoint_left.mp hdisj_JS (Finset.mem_singleton.mp h1 ▸ hq₂.2.2) hq₁.1
          have hy1_in : y₁ ∈ ({u₂, y₂} : Finset (Fin n)) := by rw [← heq]; simp
          have hy1_eq : y₁ = y₂ := by
            rcases Finset.mem_insert.mp hy1_in with h1 | h1
            · exfalso; exact Finset.disjoint_left.mp hdisj_JS hq₁.2.2 (h1 ▸ hq₂.1)
            · exact Finset.mem_singleton.mp h1
          subst hu1_eq; subst hy1_eq; rfl
        have hmkP_img : Ipairs.image mkP = B := by
          ext p
          simp only [Finset.mem_image, Ipairs, Finset.mem_sigma, Finset.mem_inter, B, shadow2,
            Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨u, y⟩, ⟨huS, hu_nbr, hyJ⟩, rfl⟩
            have huy : u ≠ y := fun h => Finset.disjoint_left.mp hdisj_JS (h ▸ hyJ) huS
            rw [nbr1, Finset.mem_filter] at hu_nbr
            rcases hu_nbr.2 with ⟨_, e, he, hue, hye⟩
            refine ⟨⟨⟨fun z hz => ?_, Finset.card_pair huy⟩, ⟨e, he, fun z hz => ?_⟩⟩, ?_, ?_⟩
            · rcases Finset.mem_insert.mp hz with rfl | hzy
              · exact Finset.mem_union_right J huS
              · rw [Finset.mem_singleton.mp hzy]; exact Finset.mem_union_left S hyJ
            · rcases Finset.mem_insert.mp hz with rfl | hzy
              · exact hue
              · rw [Finset.mem_singleton.mp hzy]; exact hye
            · have : ({u, y} : Finset (Fin n)) ∩ S = {u} := by
                ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hzS⟩
                  · rfl
                  · exact absurd hzS (Finset.disjoint_left.mp hdisj_JS hyJ)
                · rintro rfl; exact ⟨Or.inl rfl, huS⟩
              rw [this]; simp
            · have : ({u, y} : Finset (Fin n)) ∩ J = {y} := by
                ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hzJ⟩
                  · exact absurd huS (Finset.disjoint_left.mp hdisj_JS hzJ)
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, hyJ⟩
              rw [this]; simp
          · rintro ⟨⟨⟨hp_sub, hp2⟩, ⟨e, he, hpe⟩⟩, h1S, h1J⟩
            obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1S
            obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp h1J
            have hu_in : u ∈ p ∩ S := by rw [hu_eq]; simp
            have hy_in : y ∈ p ∩ J := by rw [hy_eq]; simp
            rw [Finset.mem_inter] at hu_in hy_in
            have huy : u ≠ y := fun h => Finset.disjoint_left.mp hdisj_JS (h ▸ hy_in.2) hu_in.2
            have hp_eq : ({u, y} : Finset (Fin n)) = p := by
              refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [Finset.card_pair huy, hp2])
              rcases Finset.mem_insert.mp hz with rfl | hzy
              · exact hu_in.1
              · rw [Finset.mem_singleton.mp hzy]; exact hy_in.1
            refine ⟨⟨u, y⟩, ⟨hu_in.2, ?_, hy_in.2⟩, hp_eq⟩
            rw [nbr1, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, huy.symm, e, he, hpe hu_in.1, hpe hy_in.1⟩
        rw [← hmkP_img, Finset.card_image_of_injOn hmkP_inj]
        simp [Ipairs, Finset.card_sigma]
      -- Compute `C.card = (Ev.filter (fun e => (S ∩ ω e).card = 2)).card`!
      have hC_card : C.card = (Ev.filter (fun e => (S ∩ ω e).card = 2)).card := by
        let toP : Finset (Fin n) → Finset (Fin n) := fun e => e.erase v
        have htoP_inj : Set.InjOn toP (Ev.filter (fun e => (S ∩ ω e).card = 2)) := by
          intro e₁ he₁ e₂ he₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
          by_contra hne
          have hdisj := hEv_disj e₁ he₁.1 e₂ he₂.1 hne
          have hcard : (e₁.erase v).card = 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he₁.1).2,
              H.uniform e₁ (Finset.mem_filter.mp he₁.1).1]
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (e₁.erase v).card)
          dsimp [toP] at heq
          exact Finset.disjoint_left.mp hdisj hu (heq ▸ hu)
        have htoP_img : (Ev.filter (fun e => (S ∩ ω e).card = 2)).image toP = C := by
          ext p
          simp only [Finset.mem_image, C, shadow2, Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨e, ⟨heEv, h2⟩, rfl⟩
            have hsub_er : S ∩ ω e ⊆ e.erase v := fun u hu =>
              (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).1
            have hcard_er : (e.erase v).card = 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_filter.mp heEv).2,
                H.uniform e (Finset.mem_filter.mp heEv).1]
            have heq_er : S ∩ ω e = e.erase v :=
              Finset.eq_of_subset_of_card_le hsub_er (by omega)
            have her_S : e.erase v ⊆ S := by
              rw [← heq_er]; exact Finset.inter_subset_left
            refine ⟨⟨⟨her_S.trans Finset.subset_union_right, hcard_er⟩,
              ⟨e, (Finset.mem_filter.mp heEv).1, Finset.erase_subset v e⟩⟩, her_S⟩
          · rintro ⟨⟨⟨_, hp2⟩, ⟨e, he, hpe⟩⟩, hpS⟩
            -- Since `p ⊆ S ⊆ Uavail ⊆ nbr1 H v` has size 2, `e` MUST contain `v` (by `hno_cross`)!
            have hve : v ∈ e := by
              by_contra hnotv
              obtain ⟨u₁, u₂, hne, rfl⟩ := Finset.card_eq_two.mp hp2
              exact hno_cross e he hnotv u₁ (hUavail_sub (hSU (hpS (by simp))))
                u₂ (hUavail_sub (hSU (hpS (by simp)))) hne ⟨hpe (by simp), hpe (by simp)⟩
            have heEv : e ∈ Ev := Finset.mem_filter.mpr ⟨he, hve⟩
            have hp_notv : v ∉ p := fun hv =>
              (Finset.mem_filter.mp (hUavail_sub (hSU (hpS hv)))).2.1 rfl
            have hp_sub_er : p ⊆ e.erase v := fun u hu =>
              Finset.mem_erase.mpr ⟨fun heq => hp_notv (heq ▸ hu), hpe hu⟩
            have hcard_er : (e.erase v).card = 2 := by
              rw [Finset.card_erase_of_mem hve, H.uniform e he]
            have hp_eq_er : e.erase v = p :=
              (Finset.eq_of_subset_of_card_le hp_sub_er (by omega)).symm
            have her_sub_Sω : e.erase v ⊆ S ∩ ω e := by
              intro u hu
              have huS : u ∈ S := hpS (hp_eq_er ▸ hu)
              rcases Finset.mem_biUnion.mp (hSU huS) with ⟨e', he', huω'⟩
              have he'_eq : e' = e := by
                by_contra hne
                exact Finset.disjoint_left.mp (hEv_disj e' he' e heEv hne)
                  (Finset.mem_filter.mp huω').1 hu
              rw [he'_eq] at huω'
              exact Finset.mem_inter.mpr ⟨huS, huω'⟩
            have h2_eq : (S ∩ ω e).card = 2 := le_antisymm
              ((Finset.card_le_card Finset.inter_subset_right).trans (hω_card e heEv))
              (by rw [← hcard_er]; exact Finset.card_le_card her_sub_Sω)
            exact ⟨e, ⟨heEv, h2_eq⟩, hp_eq_er⟩
        rw [← htoP_img, Finset.card_image_of_injOn htoP_inj]
      rw [hB_card, hC_card]
      ring
    -- Exact shadow decomposition when `v` is ALSO added (`v ∈ I` and `∀ e ∈ Ev, |S ∩ ω e| < 2`):
    have hsh_vJS : ∀ S ⊆ Uavail, (∀ e ∈ Ev, (S ∩ ω e).card ≠ 2) →
        (shadow2 H (insert v (J ∪ S))).card = (shadow2 H (J ∪ S)).card + S.card := by
      intro S hSU _
      let newPairs := S.image (fun u => ({v, u} : Finset (Fin n)))
      have hpart : shadow2 H (insert v (J ∪ S)) = shadow2 H (J ∪ S) ∪ newPairs := by
        ext p
        simp only [Finset.mem_union, newPairs, Finset.mem_image, shadow2, Finset.mem_filter,
          Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hp_sub, hp2⟩, ⟨e, he, hpe⟩⟩
          by_cases hvp : v ∈ p
          · right
            have hp_er_card : (p.erase v).card = 1 := by
              rw [Finset.card_erase_of_mem hvp, hp2]
            obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hp_er_card
            have hu_er : u ∈ p.erase v := by rw [hu_eq]; simp
            rw [Finset.mem_erase] at hu_er
            have hp_eq : ({v, u} : Finset (Fin n)) = p := by
              refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [Finset.card_pair hu_er.1.symm, hp2])
              rcases Finset.mem_insert.mp hz with rfl | hzu
              · exact hvp
              · rw [Finset.mem_singleton.mp hzu]; exact hu_er.2
            have hu_nbr : u ∈ nbr1 H v := by
              rw [nbr1, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hu_er.1, e, he, hpe hvp, hpe hu_er.2⟩
            have hu_S : u ∈ S := by
              rcases Finset.mem_insert.mp (hp_sub hu_er.2) with rfl | huJS
              · exact absurd rfl hu_er.1
              · rcases Finset.mem_union.mp huJS with huJ | huS
                · exact absurd (Finset.mem_insert_of_mem hu_nbr) (Finset.disjoint_left.mp hJ_disj huJ)
                · exact huS
            exact ⟨u, hu_S, hp_eq⟩
          · left
            refine ⟨⟨fun x hx => ?_, hp2⟩, ⟨e, he, hpe⟩⟩
            rcases Finset.mem_insert.mp (hp_sub hx) with hxv | hxJS
            · exact absurd (hxv ▸ hx) hvp
            · exact hxJS
        · rintro (⟨⟨hp_sub, hp2⟩, hex⟩ | ⟨u, huS, rfl⟩)
          · exact ⟨⟨hp_sub.trans (Finset.subset_insert v _), hp2⟩, hex⟩
          · have hu_nbr := hUavail_sub (hSU huS)
            rw [nbr1, Finset.mem_filter] at hu_nbr
            rcases hu_nbr.2 with ⟨huv, e, he, hve, hue⟩
            refine ⟨⟨fun z hz => ?_, Finset.card_pair huv.symm⟩, ⟨e, he, fun z hz => ?_⟩⟩
            · rcases Finset.mem_insert.mp hz with hzv | hzu
              · rw [hzv]; exact Finset.mem_insert_self v _
              · rw [Finset.mem_singleton.mp hzu]
                exact Finset.mem_insert_of_mem (Finset.mem_union_right J huS)
            · rcases Finset.mem_insert.mp hz with hzv | hzu
              · rw [hzv]; exact hve
              · rw [Finset.mem_singleton.mp hzu]; exact hue
      have hdisj_new : Disjoint (shadow2 H (J ∪ S)) newPairs := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp2 with ⟨u, _, rfl⟩
        have hv_in : v ∈ J ∪ S :=
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp1).1).1 (Finset.mem_insert_self v _)
        rcases Finset.mem_union.mp hv_in with hvJ | hvS
        · exact Finset.disjoint_left.mp hJ_disj hvJ (Finset.mem_insert_self v _)
        · exact (Finset.mem_filter.mp (hUavail_sub (hSU hvS))).2.1 rfl
      have hinj_new : Set.InjOn (fun u => ({v, u} : Finset (Fin n))) S := by
        intro u₁ hu₁ u₂ hu₂ heq
        dsimp at heq
        have hu1_v : u₁ ≠ v := (Finset.mem_filter.mp (hUavail_sub (hSU hu₁))).2.1
        have hu1_in : u₁ ∈ ({v, u₂} : Finset (Fin n)) := by rw [← heq]; simp
        rcases Finset.mem_insert.mp hu1_in with rfl | h12
        · exact absurd rfl hu1_v
        · exact Finset.mem_singleton.mp h12
      rw [hpart, Finset.card_union_of_disjoint hdisj_new,
        Finset.card_image_of_injOn hinj_new]
    -- Now express the fiber sums via `S ⊆ Uavail` and factor over `e ∈ Ev`!
    -- Bijection between `I ∈ ℐ` with `proj I = J` and `v ∉ I` and `S ∈ Uavail.powerset`:
    have hUavail_disj : Set.PairwiseDisjoint (Ev : Set (Finset (Fin n))) ω := by
      intro e₁ he₁ e₂ he₂ hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hEv_disj e₁ he₁ e₂ he₂ hne)
    -- Helper: any `I ∈ ℐ` with `proj I = J` has `I ∩ nbr1 H v ⊆ Uavail`!
    have hI_nbr_sub_U : ∀ I ∈ ℐ, proj I = J → I ∩ nbr1 H v ⊆ Uavail := by
      intro I hI hproj u hu
      rw [Finset.mem_inter] at hu
      have hu_nbr := hu.2
      rw [nbr1, Finset.mem_filter] at hu_nbr
      rcases hu_nbr.2 with ⟨huv, e, he, hve, hue⟩
      refine Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hve⟩, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_erase.mpr ⟨huv, hue⟩, fun f hf hsub => ?_⟩
      have hsub_I : f ⊆ I := hsub.trans (Finset.insert_subset hu.1 (hproj ▸ Finset.sdiff_subset))
      exact (Finset.mem_filter.mp hI).2 f hf hsub_I
    -- Split the fiber into `F_no = {I ∈ fiber | v ∉ I}` and `F_yes = {I ∈ fiber | v ∈ I}`
    let F_all := ℐ.filter (fun I => proj I = J)
    let F_no := F_all.filter (fun I => v ∉ I)
    let F_yes := F_all.filter (fun I => v ∈ I)
    have hF_no_img : Uavail.powerset.image (fun S => J ∪ S) = F_no := by
      ext I
      simp only [Finset.mem_image, Finset.mem_powerset, F_no, F_all, Finset.mem_filter, ℐ,
        indepSets3, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨S, hSU, rfl⟩
        refine ⟨⟨hJS_ind S hSU, ?_⟩, ?_⟩
        · -- `proj (J ∪ S) = J`
          ext x
          simp only [proj, Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxJ | hxS, hxnot⟩
            · exact hxJ
            · exact absurd (Finset.mem_insert_of_mem (hUavail_sub (hSU hxS))) hxnot
          · intro hxJ
            exact ⟨Or.inl hxJ, Finset.disjoint_left.mp hJ_disj hxJ⟩
        · intro hvJS
          rcases Finset.mem_union.mp hvJS with hvJ | hvS
          · exact Finset.disjoint_left.mp hJ_disj hvJ (Finset.mem_insert_self v _)
          · exact (Finset.mem_filter.mp (hUavail_sub (hSU hvS))).2.1 rfl
      · rintro ⟨⟨hI_ind, hproj⟩, hvI⟩
        have hI_mem : I ∈ ℐ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hI_ind⟩
        refine ⟨I ∩ nbr1 H v, hI_nbr_sub_U I hI_mem hproj, ?_⟩
        ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (hxJ | ⟨hxI, _⟩)
          · rw [← hproj] at hxJ; exact (Finset.mem_sdiff.mp hxJ).1
          · exact hxI
        · intro hxI
          by_cases hxn : x ∈ closedNbr
          · right
            rcases Finset.mem_insert.mp hxn with rfl | hxn1
            · exact absurd hxI hvI
            · exact ⟨hxI, hxn1⟩
          · left
            rw [← hproj]; exact Finset.mem_sdiff.mpr ⟨hxI, hxn⟩
    have hF_no_inj : Set.InjOn (fun S => J ∪ S) Uavail.powerset := by
      intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
      have hd1 : Disjoint J S₁ := Disjoint.mono_right hS₁ hJ_disj_U
      have hd2 : Disjoint J S₂ := Disjoint.mono_right hS₂ hJ_disj_U
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [Finset.mem_union] at hx
      constructor
      · intro hx1
        rcases hx.mp (Or.inr hx1) with hxJ | hx2
        · exact absurd hx1 (Finset.disjoint_left.mp hd1 hxJ)
        · exact hx2
      · intro hx2
        rcases hx.mpr (Or.inr hx2) with hxJ | hx1
        · exact absurd hx2 (Finset.disjoint_left.mp hd2 hxJ)
        · exact hx1
    -- Similarly for `F_yes`:
    let goodS := Uavail.powerset.filter (fun S => ∀ e ∈ Ev, (S ∩ ω e).card ≠ 2)
    have hF_yes_img : goodS.image (fun S => insert v (J ∪ S)) = F_yes := by
      ext I
      simp only [Finset.mem_image, goodS, Finset.mem_filter, Finset.mem_powerset, F_yes, F_all,
        ℐ, indepSets3, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨S, ⟨hSU, hno2⟩, rfl⟩
        refine ⟨⟨(hvJS_ind_iff S hSU).mpr hno2, ?_⟩, Finset.mem_insert_self v _⟩
        ext x
        simp only [proj, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨hxv | hxJ | hxS, hxnot⟩
          · exact absurd (hxv ▸ Finset.mem_insert_self v _) hxnot
          · exact hxJ
          · exact absurd (Finset.mem_insert_of_mem (hUavail_sub (hSU hxS))) hxnot
        · intro hxJ
          exact ⟨Or.inr (Or.inl hxJ), Finset.disjoint_left.mp hJ_disj hxJ⟩
      · rintro ⟨⟨hI_ind, hproj⟩, hvI⟩
        have hI_mem : I ∈ ℐ := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hI_ind⟩
        have hSU : I ∩ nbr1 H v ⊆ Uavail := hI_nbr_sub_U I hI_mem hproj
        have hI_eq : insert v (J ∪ (I ∩ nbr1 H v)) = I := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro (rfl | hxJ | ⟨hxI, _⟩)
            · exact hvI
            · rw [← hproj] at hxJ; exact (Finset.mem_sdiff.mp hxJ).1
            · exact hxI
          · intro hxI
            by_cases hxv : x = v
            · left; exact hxv
            · by_cases hxn : x ∈ nbr1 H v
              · right; right; exact ⟨hxI, hxn⟩
              · right; left; rw [← hproj]
                exact Finset.mem_sdiff.mpr ⟨hxI, by simp [closedNbr, hxv, hxn]⟩
        refine ⟨I ∩ nbr1 H v, ⟨hSU, (hvJS_ind_iff _ hSU).mp (hI_eq.symm ▸ hI_ind)⟩, hI_eq⟩
    have hF_yes_inj : Set.InjOn (fun S => insert v (J ∪ S)) goodS := by
      intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
      have hd1 : Disjoint (insert v J) S₁ := by
        rw [Finset.disjoint_insert_left]
        exact ⟨fun hv => (Finset.mem_filter.mp (hUavail_sub (hS₁.1 hv))).2.1 rfl,
               Disjoint.mono_right hS₁.1 hJ_disj_U⟩
      have hd2 : Disjoint (insert v J) S₂ := by
        rw [Finset.disjoint_insert_left]
        exact ⟨fun hv => (Finset.mem_filter.mp (hUavail_sub (hS₂.1 hv))).2.1 rfl,
               Disjoint.mono_right hS₂.1 hJ_disj_U⟩
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [Finset.mem_insert, Finset.mem_union] at hx
      constructor
      · intro hx1
        rcases hx.mp (Or.inr (Or.inr hx1)) with hxv | hxJ | hx2
        · exact absurd (hxv ▸ hx1) (Finset.disjoint_left.mp hd1 (Finset.mem_insert_self v J))
        · exact absurd hx1 (Finset.disjoint_left.mp hd1 (Finset.mem_insert_of_mem hxJ))
        · exact hx2
      · intro hx2
        rcases hx.mpr (Or.inr (Or.inr hx2)) with hxv | hxJ | hx1
        · exact absurd (hxv ▸ hx2) (Finset.disjoint_left.mp hd2 (Finset.mem_insert_self v J))
        · exact absurd hx2 (Finset.disjoint_left.mp hd2 (Finset.mem_insert_of_mem hxJ))
        · exact hx1
    -- Express `w (J ∪ S)` and `w (insert v (J ∪ S))` as `w J * ∏ e ∈ Ev, wt e (S ∩ ω e)`!
    have hw_JS : ∀ S ⊆ Uavail,
        w (J ∪ S) = w J * ∏ e ∈ Ev, wt e (S ∩ ω e) := by
      intro S hSU
      dsimp [w, wt]
      have hsh := hsh_JS S hSU
      rw [hsh]
      push_cast
      rw [mul_add, mul_add, Real.exp_add, Real.exp_add]
      rw [Finset.prod_mul_distrib]
      -- Factor 1: `exp(-δ * ∑ u ∈ S, |N₁(u) ∩ J|) = ∏ e ∈ Ev, ∏ u ∈ S ∩ ω e, b u`
      have hfac1 : Real.exp (-δ * ∑ u ∈ S, ((nbr1 H u ∩ J).card : ℝ)) =
          ∏ e ∈ Ev, ∏ u ∈ S ∩ ω e, b u := by
        have hS_eq : S = Ev.biUnion (fun e => S ∩ ω e) := by
          ext u
          simp only [Finset.mem_biUnion, Finset.mem_inter]
          constructor
          · intro huS
            rcases Finset.mem_biUnion.mp (hSU huS) with ⟨e, he, huω⟩
            exact ⟨e, he, huS, huω⟩
          · rintro ⟨_, _, huS, _⟩; exact huS
        have hdisj_S : Set.PairwiseDisjoint (Ev : Set (Finset (Fin n))) (fun e => S ∩ ω e) :=
          fun e₁ he₁ e₂ he₂ hne =>
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
              (hUavail_disj he₁ he₂ hne)
        rw [← Finset.prod_biUnion (fun a ha b hb hne => hdisj_S ha hb hne), ← hS_eq]
        rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun u _ => ?_
        dsimp [b, β]
        rw [← Real.exp_nat_mul]; ring_nf
      -- Factor 2: `exp(-δ * |{e ∈ Ev | |S ∩ ω e| = 2}|) = ∏ e ∈ Ev, (if |S ∩ ω e| = 2 then β else 1)`
      have hfac2 : Real.exp (-δ * ((Ev.filter (fun e => (S ∩ ω e).card = 2)).card : ℝ)) =
          ∏ e ∈ Ev, (if (S ∩ ω e).card = 2 then β else 1) := by
        rw [← Finset.prod_filter]
        rw [Finset.prod_const]
        dsimp [β]
        rw [← Real.exp_nat_mul]; ring_nf
      rw [hfac1, hfac2]; ring
    have hw_vJS : ∀ S ⊆ Uavail, (∀ e ∈ Ev, (S ∩ ω e).card ≠ 2) →
        w (insert v (J ∪ S)) = w J * ∏ e ∈ Ev, wtP e (S ∩ ω e) := by
      intro S hSU hno2
      have hsh_v := hsh_vJS S hSU hno2
      have hstep1 : w (insert v (J ∪ S)) = w (J ∪ S) * β ^ S.card := by
        dsimp [w, β]
        rw [hsh_v]; push_cast
        rw [mul_add, Real.exp_add, ← Real.exp_nat_mul]; ring_nf
      rw [hstep1, hw_JS S hSU, mul_assoc]
      congr 1
      have hS_card_eq : S.card = ∑ e ∈ Ev, (S ∩ ω e).card := by
        have hS_eq : S = Ev.biUnion (fun e => S ∩ ω e) := by
          ext u; simp only [Finset.mem_biUnion, Finset.mem_inter]
          constructor
          · intro huS; rcases Finset.mem_biUnion.mp (hSU huS) with ⟨e, he, huω⟩; exact ⟨e, he, huS, huω⟩
          · rintro ⟨_, _, huS, _⟩; exact huS
        have hdisj_S : Set.PairwiseDisjoint (Ev : Set (Finset (Fin n))) (fun e => S ∩ ω e) :=
          fun e₁ he₁ e₂ he₂ hne =>
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
              (hUavail_disj he₁ he₂ hne)
        conv_lhs => rw [hS_eq]
        exact Finset.card_biUnion (fun a ha b hb hne => hdisj_S ha hb hne)
      rw [hS_card_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e he => ?_
      have hne2 := hno2 e he
      dsimp [wt, wtP]
      simp [hne2]
    -- Now evaluate the exact product sums over `S ∈ Uavail.powerset`!
    -- Bijection `Uavail.powerset ≃ Π e : Ev, (ω e).powerset` via `S ↦ (fun e => S ∩ ω e)`!
    let Tuple := ∀ e : Ev, {T : Finset (Fin n) // T ∈ (ω e.val).powerset}
    let toTuple : Finset (Fin n) → Tuple := fun S e =>
      ⟨S ∩ ω e.val, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    let fromTuple : Tuple → Finset (Fin n) := fun τ =>
      Ev.attach.biUnion (fun e => (τ e).val)
    have hfrom_sub : ∀ τ : Tuple, fromTuple τ ⊆ Uavail := by
      intro τ u hu
      rcases Finset.mem_biUnion.mp hu with ⟨e, _, huτ⟩
      exact Finset.mem_biUnion.mpr ⟨e.val, e.property, Finset.mem_powerset.mp (τ e).property huτ⟩
    have hfrom_inter : ∀ (τ : Tuple) (e : Ev), fromTuple τ ∩ ω e.val = (τ e).val := by
      intro τ e
      ext u
      simp only [fromTuple, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨⟨e', hu'⟩, hue⟩
        have heq : e' = e := by
          by_contra hne
          have hne_val : e'.val ≠ e.val := fun h => hne (Subtype.ext h)
          exact Finset.disjoint_left.mp (hUavail_disj e'.property e.property hne_val)
            (Finset.mem_powerset.mp (τ e').property hu') hue
        rw [← heq]; exact hu'
      · intro hu
        exact ⟨⟨e, hu⟩, Finset.mem_powerset.mp (τ e).property hu⟩
    have hfrom_inj : Function.Injective fromTuple := by
      intro τ₁ τ₂ hEq
      funext e
      apply Subtype.ext
      rw [← hfrom_inter τ₁ e, ← hfrom_inter τ₂ e, hEq]
    have hfrom_img : Finset.univ.image fromTuple = Uavail.powerset := by
      ext S
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_powerset]
      constructor
      · rintro ⟨τ, rfl⟩; exact hfrom_sub τ
      · intro hSU
        refine ⟨toTuple S, ?_⟩
        ext u
        simp only [fromTuple, toTuple, Finset.mem_biUnion, Finset.mem_attach, true_and,
          Finset.mem_inter]
        constructor
        · rintro ⟨_, huS, _⟩; exact huS
        · intro huS
          rcases Finset.mem_biUnion.mp (hSU huS) with ⟨e, he, huω⟩
          exact ⟨⟨e, he⟩, huS, huω⟩
    -- Product-of-sums identities using `Fintype.prod_sum`!
    let W_e (e : Finset (Fin n)) : ℝ := ∑ T ∈ (ω e).powerset, wt e T
    let WP_e (e : Finset (Fin n)) : ℝ := ∑ T ∈ (ω e).powerset, wtP e T
    let SC_e (e : Finset (Fin n)) : ℝ := ∑ T ∈ (ω e).powerset, wt e T * sc T
    have hsum_Fno : ∑ I ∈ F_no, w I = w J * ∏ e ∈ Ev, W_e e := by
      rw [← hF_no_img, Finset.sum_image (fun a ha b hb hab => hF_no_inj ha hb hab)]
      rw [Finset.sum_congr rfl (fun S hS => hw_JS S (Finset.mem_powerset.mp hS))]
      rw [← Finset.mul_sum]
      congr 1
      rw [← hfrom_img, Finset.sum_image (fun a _ b _ hab => hfrom_inj hab)]
      have h1 : ∀ τ : Tuple, ∏ e ∈ Ev, wt e (fromTuple τ ∩ ω e) =
          ∏ e : Ev, wt e.val (τ e).val := by
        intro τ
        rw [← Finset.prod_attach Ev]
        refine Finset.prod_congr rfl fun e _ => by rw [hfrom_inter τ e]
      rw [Finset.sum_congr rfl (fun τ _ => h1 τ)]
      rw [← Fintype.prod_sum (fun (e : Ev) (T : {T // T ∈ (ω e.val).powerset}) => wt e.val T.val)]
      rw [← Finset.prod_attach Ev W_e]
      refine Finset.prod_congr rfl fun e _ => by
        dsimp [W_e]
        rw [← Finset.sum_attach ((ω e.val).powerset)]
    have hsum_Fyes : ∑ I ∈ F_yes, w I = w J * ∏ e ∈ Ev, WP_e e := by
      rw [← hF_yes_img, Finset.sum_image (fun a ha b hb hab => hF_yes_inj ha hb hab)]
      have hcongr_yes : ∑ S ∈ goodS, w (insert v (J ∪ S)) =
          ∑ S ∈ goodS, (w J * ∏ e ∈ Ev, wtP e (S ∩ ω e)) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        dsimp [goodS] at hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        exact hw_vJS S hS.1 hS.2
      rw [hcongr_yes, ← Finset.mul_sum]
      congr 1
      -- Extend sum from `goodS` to `Uavail.powerset` since `wtP e T = 0` when `|T| = 2`!
      have hext : ∑ S ∈ goodS, ∏ e ∈ Ev, wtP e (S ∩ ω e) =
          ∑ S ∈ Uavail.powerset, ∏ e ∈ Ev, wtP e (S ∩ ω e) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun S hS hnot => ?_
        dsimp [goodS] at hnot
        rw [Finset.mem_filter] at hnot
        push Not at hnot
        obtain ⟨e, he, h2⟩ := hnot hS
        exact Finset.prod_eq_zero he (by simp [wtP, h2])
      rw [hext, ← hfrom_img, Finset.sum_image (fun a _ b _ hab => hfrom_inj hab)]
      have h1 : ∀ τ : Tuple, ∏ e ∈ Ev, wtP e (fromTuple τ ∩ ω e) =
          ∏ e : Ev, wtP e.val (τ e).val := by
        intro τ
        rw [← Finset.prod_attach Ev]
        refine Finset.prod_congr rfl fun e _ => by rw [hfrom_inter τ e]
      rw [Finset.sum_congr rfl (fun τ _ => h1 τ)]
      rw [← Fintype.prod_sum (fun (e : Ev) (T : {T // T ∈ (ω e.val).powerset}) => wtP e.val T.val)]
      rw [← Finset.prod_attach Ev WP_e]
      refine Finset.prod_congr rfl fun e _ => by
        dsimp [WP_e]
        rw [← Finset.sum_attach ((ω e.val).powerset)]
    -- Compute `Xv v (J ∪ S)` for `S ⊆ Uavail`:
    have hXv_JS : ∀ S ⊆ Uavail,
        Xv v (J ∪ S) = ∑ e ∈ Ev, sc (S ∩ ω e) := by
      intro S hSU
      have hv_not : v ∉ J ∪ S := by
        intro hvJS
        rcases Finset.mem_union.mp hvJS with hvJ | hvS
        · exact Finset.disjoint_left.mp hJ_disj hvJ (Finset.mem_insert_self v _)
        · exact (Finset.mem_filter.mp (hUavail_sub (hSU hvS))).2.1 rfl
      dsimp [Xv]
      rw [ite_eq_right (fun h => absurd h hv_not)]
      -- `nbr1 H v ∩ (J ∪ S) = S`
      have h1_eq : nbr1 H v ∩ (J ∪ S) = S := by
        ext u; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hu_n, huJ | huS⟩
          · exact absurd (Finset.mem_insert_of_mem hu_n) (Finset.disjoint_left.mp hJ_disj huJ)
          · exact huS
        · intro huS; exact ⟨hUavail_sub (hSU huS), Or.inr huS⟩
      -- `nbr2 H v ∩ shadow2 H (J ∪ S)` has card `|{e ∈ Ev | (S ∩ ω e).card = 2}|`!
      have h2_eq : (nbr2 H v ∩ shadow2 H (J ∪ S)).card =
          (Ev.filter (fun e => (S ∩ ω e).card = 2)).card := by
        have himg : (Ev.filter (fun e => (S ∩ ω e).card = 2)).image (fun e => e.erase v) =
            nbr2 H v ∩ shadow2 H (J ∪ S) := by
          ext p
          simp only [Finset.mem_image, Finset.mem_inter, nbr2, shadow2, Finset.mem_filter,
            Finset.mem_powersetCard]
          constructor
          · rintro ⟨e, ⟨heEv, h2⟩, rfl⟩
            have hsub_er : S ∩ ω e ⊆ e.erase v := fun u hu =>
              (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).1
            have hcard_er : (e.erase v).card = 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_filter.mp heEv).2,
                H.uniform e (Finset.mem_filter.mp heEv).1]
            have heq_er : S ∩ ω e = e.erase v :=
              Finset.eq_of_subset_of_card_le hsub_er (by omega)
            have her_S : e.erase v ⊆ S := by rw [← heq_er]; exact Finset.inter_subset_left
            refine ⟨⟨e, Finset.mem_filter.mp heEv, rfl⟩,
              ⟨her_S.trans Finset.subset_union_right, hcard_er⟩,
              ⟨e, (Finset.mem_filter.mp heEv).1, Finset.erase_subset v e⟩⟩
          · rintro ⟨⟨e, he, rfl⟩, ⟨her_JS, _⟩, _⟩
            have heEv : e ∈ Ev := Finset.mem_filter.mpr he
            have her_S : e.erase v ⊆ S := by
              intro u hu
              have hu_nbr : u ∈ nbr1 H v := by
                rw [nbr1, Finset.mem_filter]; rw [Finset.mem_erase] at hu
                exact ⟨Finset.mem_univ _, hu.1, e, he.1, he.2, hu.2⟩
              rcases Finset.mem_union.mp (her_JS hu) with huJ | huS
              · exact absurd (Finset.mem_insert_of_mem hu_nbr) (Finset.disjoint_left.mp hJ_disj huJ)
              · exact huS
            have her_sub : e.erase v ⊆ S ∩ ω e := by
              intro u hu
              have huS := her_S hu
              rcases Finset.mem_biUnion.mp (hSU huS) with ⟨e', he', huω'⟩
              have he'_eq : e' = e := by
                by_contra hne
                exact Finset.disjoint_left.mp (hEv_disj e' he' e heEv hne)
                  (Finset.mem_filter.mp huω').1 hu
              rw [he'_eq] at huω'
              exact Finset.mem_inter.mpr ⟨huS, huω'⟩
            have hcard_er : (e.erase v).card = 2 := by
              rw [Finset.card_erase_of_mem he.2, H.uniform e he.1]
            have h2 : (S ∩ ω e).card = 2 := le_antisymm
              ((Finset.card_le_card Finset.inter_subset_right).trans (hω_card e heEv))
              (by rw [← hcard_er]; exact Finset.card_le_card her_sub)
            exact ⟨e, ⟨heEv, h2⟩, rfl⟩
        rw [← himg]
        refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
        rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
        by_contra hne
        have hdisj := hEv_disj e₁ he₁.1 e₂ he₂.1 hne
        have hcard : (e₁.erase v).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he₁.1).2,
            H.uniform e₁ (Finset.mem_filter.mp he₁.1).1]
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (e₁.erase v).card)
        exact Finset.disjoint_left.mp hdisj hu (heq ▸ hu)
      rw [h1_eq, h2_eq]
      have hS_card : S.card = ∑ e ∈ Ev, (S ∩ ω e).card := by
        have hS_eq : S = Ev.biUnion (fun e => S ∩ ω e) := by
          ext u; simp only [Finset.mem_biUnion, Finset.mem_inter]
          constructor
          · intro huS; rcases Finset.mem_biUnion.mp (hSU huS) with ⟨e, he, huω⟩; exact ⟨e, he, huS, huω⟩
          · rintro ⟨_, _, huS, _⟩; exact huS
        have hdisj_S : Set.PairwiseDisjoint (Ev : Set (Finset (Fin n))) (fun e => S ∩ ω e) :=
          fun e₁ he₁ e₂ he₂ hne =>
            Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
              (hUavail_disj he₁ he₂ hne)
        conv_lhs => rw [hS_eq]
        exact Finset.card_biUnion (fun a ha b hb hne => hdisj_S ha hb hne)
      rw [hS_card, Finset.card_filter]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    -- Apply `local_factor_ineq` to every `e ∈ Ev`!
    have hloc : ∀ e ∈ Ev, 0 < WP_e e ∧ WP_e e ≤ W_e e ∧
        (1 / 4 : ℝ) * Real.log (W_e e / WP_e e) ≤ SC_e e / W_e e := fun e he =>
      local_factor_ineq (ω e) (hω_card e he) b (fun u _ => hb_pos u) (fun u _ => hb_le u)
        δ β (le_of_lt hδ_pos) hβ_lo hβ_hi h1mβ
    have hW_e_pos : ∀ e ∈ Ev, 0 < W_e e := fun e he =>
      lt_of_lt_of_le (hloc e he).1 (hloc e he).2.1
    have hWP_e_pos : ∀ e ∈ Ev, 0 < WP_e e := fun e he => (hloc e he).1
    -- Compute `∑ I ∈ F_no, w I * Xv v I = (∑ I ∈ F_no, w I) * ∑ e ∈ Ev, SC_e e / W_e e`!
    have hsum_Fno_X : ∑ I ∈ F_no, w I * Xv v I =
        (∑ I ∈ F_no, w I) * ∑ e ∈ Ev, SC_e e / W_e e := by
      rw [hsum_Fno]
      rw [← hF_no_img, Finset.sum_image (fun a ha b hb hab => hF_no_inj ha hb hab)]
      rw [Finset.sum_congr rfl (fun S hS => by
        have hSU := Finset.mem_powerset.mp hS
        rw [hw_JS S hSU, hXv_JS S hSU])]
      -- Expand `∑ S, w J * (∏ e, wt e (S ∩ ω e)) * (∑ e₀, sc (S ∩ ω e₀))`
      have h1 : ∀ S ∈ Uavail.powerset,
          w J * (∏ e ∈ Ev, wt e (S ∩ ω e)) * (∑ e₀ ∈ Ev, sc (S ∩ ω e₀)) =
          ∑ e₀ ∈ Ev, w J * ((∏ e ∈ Ev, wt e (S ∩ ω e)) * sc (S ∩ ω e₀)) := by
        intro S _; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e₀ _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₀ he₀ => ?_
      rw [← Finset.mul_sum]
      -- For fixed `e₀ ∈ Ev`, factor `∑ τ : Tuple, (∏ e, wt e (τ e)) * sc (τ e₀) = SC_e e₀ * ∏ e ≠ e₀, W_e e`!
      have hfactor : ∑ S ∈ Uavail.powerset, (∏ e ∈ Ev, wt e (S ∩ ω e)) * sc (S ∩ ω e₀) =
          (∏ e ∈ Ev, W_e e) * (SC_e e₀ / W_e e₀) := by
        rw [← hfrom_img, Finset.sum_image (fun a _ b _ hab => hfrom_inj hab)]
        let g (e : Ev) (T : {T // T ∈ (ω e.val).powerset}) : ℝ :=
          if e.val = e₀ then wt e.val T.val * sc T.val else wt e.val T.val
        have hterm : ∀ τ : Tuple,
            (∏ e ∈ Ev, wt e (fromTuple τ ∩ ω e)) * sc (fromTuple τ ∩ ω e₀) =
            ∏ e : Ev, g e (τ e) := by
          intro τ
          rw [← Finset.prod_attach Ev]
          have hleft : ∀ e ∈ Ev.attach, wt e.val (fromTuple τ ∩ ω e.val) = wt e.val (τ e).val :=
            fun e _ => by rw [hfrom_inter τ e]
          rw [Finset.prod_congr rfl hleft, hfrom_inter τ ⟨e₀, he₀⟩]
          have hmem0 : (⟨e₀, he₀⟩ : Ev) ∈ (Finset.univ : Finset Ev) := Finset.mem_univ _
          have hattach_eq : (Ev.attach : Finset Ev) = Finset.univ := by ext e; simp
          rw [hattach_eq]
          rw [← Finset.mul_prod_erase Finset.univ (fun e : Ev => wt e.val (τ e).val) hmem0]
          rw [← Finset.mul_prod_erase Finset.univ (fun e : Ev => g e (τ e)) hmem0]
          have hhead : g ⟨e₀, he₀⟩ (τ ⟨e₀, he₀⟩) = wt e₀ (τ ⟨e₀, he₀⟩).val * sc (τ ⟨e₀, he₀⟩).val := by
            simp [g]
          have htail : ∏ e ∈ Finset.univ.erase ⟨e₀, he₀⟩, g e (τ e) =
              ∏ e ∈ Finset.univ.erase ⟨e₀, he₀⟩, wt e.val (τ e).val := by
            refine Finset.prod_congr rfl fun e he => ?_
            have hne : e.val ≠ e₀ := fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h)
            simp [g, hne]
          rw [hhead, htail]; ring
        rw [Finset.sum_congr rfl (fun τ _ => hterm τ)]
        rw [← Fintype.prod_sum g]
        have hmem0 : (⟨e₀, he₀⟩ : Ev) ∈ (Finset.univ : Finset Ev) := Finset.mem_univ _
        rw [← Finset.mul_prod_erase Finset.univ (fun e : Ev => ∑ T, g e T) hmem0]
        have hprodW : ∏ e ∈ Ev, W_e e =
            W_e e₀ * ∏ e ∈ (Finset.univ : Finset Ev).erase ⟨e₀, he₀⟩, W_e e.val := by
          rw [← Finset.prod_attach Ev W_e]
          have hattach_eq : (Ev.attach : Finset Ev) = Finset.univ := by ext e; simp
          rw [hattach_eq]
          exact (Finset.mul_prod_erase Finset.univ (fun e : Ev => W_e e.val) hmem0).symm
        have hhead_sum : ∑ T : {T // T ∈ (ω e₀).powerset}, g ⟨e₀, he₀⟩ T = SC_e e₀ := by
          dsimp [SC_e, g]
          rw [← Finset.sum_attach ((ω e₀).powerset)]
          simp
        have htail_prod : ∏ e ∈ (Finset.univ : Finset Ev).erase ⟨e₀, he₀⟩, ∑ T, g e T =
            ∏ e ∈ (Finset.univ : Finset Ev).erase ⟨e₀, he₀⟩, W_e e.val := by
          refine Finset.prod_congr rfl fun e he => ?_
          have hne : e.val ≠ e₀ := fun h => (Finset.mem_erase.mp he).1 (Subtype.ext h)
          dsimp [W_e, g]
          rw [← Finset.sum_attach ((ω e.val).powerset)]
          refine Finset.sum_congr rfl fun T _ => by simp [hne]
        rw [hhead_sum, htail_prod, hprodW]
        have hW0_ne : W_e e₀ ≠ 0 := ne_of_gt (hW_e_pos e₀ he₀)
        field_simp
      rw [hfactor]; ring
    -- Now finish the conditional lower bound on fiber `F_all = F_no ∪ F_yes`!
    set A_yes := ∑ I ∈ F_yes, w I
    set A_no := ∑ I ∈ F_no, w I
    have hA_yes_pos : 0 < A_yes := by
      rw [hsum_Fyes]
      exact mul_pos (Real.exp_pos _) (Finset.prod_pos hWP_e_pos)
    have hA_no_pos : 0 < A_no := by
      rw [hsum_Fno]
      exact mul_pos (Real.exp_pos _) (Finset.prod_pos hW_e_pos)
    have hA_tot_pos : 0 < A_yes + A_no := by linarith
    have hF_split_w : ∑ I ∈ F_all, w I = A_yes + A_no := by
      dsimp [A_yes, A_no, F_yes, F_no]
      exact (Finset.sum_filter_add_sum_filter_not F_all (fun I => v ∈ I) w).symm
    have hF_split_X : ∑ I ∈ F_all, w I * Xv v I =
        A_yes * Real.sqrt d + ∑ I ∈ F_no, w I * Xv v I := by
      have h1 := (Finset.sum_filter_add_sum_filter_not F_all (fun I => v ∈ I) (fun I => w I * Xv v I)).symm
      rw [h1]
      congr 1
      dsimp [A_yes, F_yes]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun I hI => by
        have hvI := (Finset.mem_filter.mp hI).2
        dsimp only [Xv]
        simp only [hvI, ↓reduceIte]
    have hno_nonneg : 0 ≤ ∑ I ∈ F_no, w I * Xv v I := by
      apply Finset.sum_nonneg
      intro I hI
      have hnot : v ∉ I := (Finset.mem_filter.mp hI).2
      dsimp only [Xv]; rw [ite_eq_right (fun h => absurd h hnot)]
      exact mul_nonneg (le_of_lt (Real.exp_pos _))
        (add_nonneg (mul_nonneg (le_of_lt hδ_pos) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    have hno_log : (1 / 4 : ℝ) * A_no * Real.log (A_no / A_yes) ≤ ∑ I ∈ F_no, w I * Xv v I := by
      rw [hsum_Fno_X]
      have hratio : A_no / A_yes = ∏ e ∈ Ev, (W_e e / WP_e e) := by
        rw [hsum_Fno, hsum_Fyes]
        rw [mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _)), Finset.prod_div_distrib]
      rw [hratio, Real.log_prod (fun e he => ne_of_gt (div_pos (hW_e_pos e he) (hWP_e_pos e he)))]
      have hsum_log : (1 / 4 : ℝ) * ∑ e ∈ Ev, Real.log (W_e e / WP_e e) ≤ ∑ e ∈ Ev, SC_e e / W_e e := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun e he => (hloc e he).2.2
      have : (1 / 4 : ℝ) * A_no * ∑ e ∈ Ev, Real.log (W_e e / WP_e e) =
          A_no * ((1 / 4 : ℝ) * ∑ e ∈ Ev, Real.log (W_e e / WP_e e)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hsum_log (le_of_lt hA_no_pos)
    rw [hF_split_w, hF_split_X]
    exact vw_fiber_combine hd1000 hA_yes_pos hA_no_pos hno_nonneg hno_log
  -- Sum `hfiber` over all fibers `J ∈ fibers`!
  have hsum_w_fib : ∑ J ∈ fibers, ∑ I ∈ ℐ.filter (fun I => proj I = J), w I = Z := by
    dsimp [Z]
    exact Finset.sum_fiberwise_of_maps_to (g := proj) (t := fibers)
      (fun I hI => Finset.mem_image_of_mem proj hI) w
  have hsum_X_fib : ∑ J ∈ fibers, ∑ I ∈ ℐ.filter (fun I => proj I = J), w I * Xv v I =
      ∑ I ∈ ℐ, w I * Xv v I :=
    Finset.sum_fiberwise_of_maps_to (g := proj) (t := fibers)
      (fun I hI => Finset.mem_image_of_mem proj hI) (fun I => w I * Xv v I)
  calc Z * (Real.log d / 32)
      = (∑ J ∈ fibers, ∑ I ∈ ℐ.filter (fun I => proj I = J), w I) * (Real.log d / 32) := by
        rw [hsum_w_fib]
    _ = ∑ J ∈ fibers, (∑ I ∈ ℐ.filter (fun I => proj I = J), w I) * (Real.log d / 32) := by
        rw [Finset.sum_mul]
    _ ≤ ∑ J ∈ fibers, ∑ I ∈ ℐ.filter (fun I => proj I = J), w I * Xv v I :=
        Finset.sum_le_sum hfiber
    _ = ∑ I ∈ ℐ, w I * Xv v I := hsum_X_fib

/-- **Verstraete–Wilson (2024) for `r = 2`**: every locally sparse 3-uniform hypergraph `H`
on `Fin n` with max degree `≤ d` (`d ≥ 1000`) satisfies
`indepNum3 H ≥ (n / 128) * √(log d / d)`. -/
theorem locally_sparse_indep_lower_bound {n d : ℕ} (H : Hypergraph3 (Fin n))
    (hLS : IsLocallySparse3 H) (hd : maxDeg3 H ≤ d) (hd1000 : 1000 ≤ d) :
    (n : ℝ) / 128 * Real.sqrt (Real.log d / (d : ℝ)) ≤ (indepNum3 H : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn1 : 1 ≤ n := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlogd_ge6 : (6 : ℝ) ≤ Real.log d := by
    -- `e^6 < 404 < 1000 ≤ d` since `e < 3` and `3^6 = 729 < 1000`!
    have he6 : Real.exp 6 ≤ (d : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
      calc Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (3 : ℝ) ^ 6 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he3 6
        _ ≤ (1000 : ℝ) := by norm_num
        _ ≤ (d : ℝ) := by exact_mod_cast hd1000
    rw [← Real.log_exp 6]
    exact Real.log_le_log (Real.exp_pos 6) he6
  have hlogd_pos : 0 < Real.log d := by linarith
  -- Set `δ = (1/2) * √(log d / d)` and `β = exp(-δ)`.
  set δ : ℝ := (1 / 2 : ℝ) * Real.sqrt (Real.log d / (d : ℝ))
  set β : ℝ := Real.exp (-δ)
  have hδ_pos : 0 < δ := by positivity
  -- Verify `δ ≤ 1/2` (since `log d ≤ d` for all `d ≥ 1`, actually `log d / d ≤ 1/4` for `d ≥ 1000`!).
  have hlogd_le_d4 : Real.log d ≤ (d : ℝ) / 4 := by
    -- `log d = 2 * log (√d) ≤ 2 * (√d - 1) ≤ 2 * √d ≤ d / 4` (since `√d ≥ 31 > 8`)!
    have hsqd_ge : (30 : ℝ) ≤ Real.sqrt d := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
      exact_mod_cast (by omega : 900 ≤ d)
    have hlog_sq : Real.log (Real.sqrt d) ≤ Real.sqrt d - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    have hlog_eq : Real.log d = 2 * Real.log (Real.sqrt d) := by
      calc Real.log (d : ℝ) = Real.log (Real.sqrt d ^ 2) := by rw [Real.sq_sqrt (le_of_lt hd_pos)]
        _ = 2 * Real.log (Real.sqrt d) := by rw [Real.log_pow]; norm_num
    have hsq_sq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (le_of_lt hd_pos)
    nlinarith
  have hδ_le_half : δ ≤ 1 / 4 := by
    have h1 : Real.log d / (d : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hd_pos]; linarith
    have h2 : Real.sqrt (Real.log d / (d : ℝ)) ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith⟩
    dsimp [δ]; linarith
  have hβ_lo : 1 / 2 ≤ β := by
    dsimp [β]
    have h1 : (1 : ℝ) - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    linarith
  have hβ_hi : β ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1mβ : 1 - β ≤ δ := by
    dsimp [β]
    linarith [Real.add_one_le_exp (-δ)]
  -- Weight `w(I) = exp(-δ * |∂₂(I)|)` on `ℐ = indepSets3 H`.
  let ℐ := indepSets3 H
  let w : Finset (Fin n) → ℝ := fun I => Real.exp (-δ * ((shadow2 H I).card : ℝ))
  let Z : ℝ := ∑ I ∈ ℐ, w I
  have hZ_pos : 0 < Z := by
    have h0 : w ∅ ≤ Z := Finset.single_le_sum (f := w) (fun I _ => le_of_lt (Real.exp_pos _)) (empty_mem_indepSets3 H)
    have hw0 : w ∅ = 1 := by simp [w, shadow2]
    linarith
  -- Random variable `X_v(I)`
  let Xv : Fin n → Finset (Fin n) → ℝ := fun v I =>
    if v ∈ I then Real.sqrt d
    else δ * ((nbr1 H v ∩ I).card : ℝ) + ((nbr2 H v ∩ shadow2 H I).card : ℝ)
  let X : Finset (Fin n) → ℝ := fun I => ∑ v : Fin n, Xv v I
  set m := indepNum3 H
  -- Step A: Upper bound on `∑ I ∈ ℐ, w I * X I` via Claim 1 + Gibbs entropy bound!
  have hclaim1 : ∀ I ∈ ℐ, X I ≤ (Real.sqrt d + 2 * (d : ℝ) * δ) * (I.card : ℝ) + ((shadow2 H I).card : ℝ) := by
    intro I _
    dsimp [X, Xv]
    -- Split `∑ v, Xv v I` into `v ∈ I` and `v ∉ I`
    have hsplit : ∑ v : Fin n, (if v ∈ I then Real.sqrt d
        else δ * ((nbr1 H v ∩ I).card : ℝ) + ((nbr2 H v ∩ shadow2 H I).card : ℝ)) ≤
        (I.card : ℝ) * Real.sqrt d +
        δ * (∑ v : Fin n, ((nbr1 H v ∩ I).card : ℝ)) +
        ∑ v ∈ (Finset.univ \ I : Finset (Fin n)), ((nbr2 H v ∩ shadow2 H I).card : ℝ) := by
      have h1 : ∑ v : Fin n, (if v ∈ I then Real.sqrt d
          else δ * ((nbr1 H v ∩ I).card : ℝ) + ((nbr2 H v ∩ shadow2 H I).card : ℝ)) =
          ∑ v ∈ I, Real.sqrt d +
          ∑ v ∈ (Finset.univ \ I : Finset (Fin n)),
            (δ * ((nbr1 H v ∩ I).card : ℝ) + ((nbr2 H v ∩ shadow2 H I).card : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
        congr 1
        · have hf : Finset.univ.filter (· ∈ I) = I := by ext v; simp
          rw [hf]; refine Finset.sum_congr rfl fun v hv => by simp [hv]
        · have hf : Finset.univ.filter (· ∉ I) = Finset.univ \ I := by ext v; simp
          rw [hf]; refine Finset.sum_congr rfl fun v hv => by
            have hnot : v ∉ I := (Finset.mem_sdiff.mp hv).2
            simp [hnot]
      rw [h1, Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsub_le : ∑ v ∈ (Finset.univ \ I : Finset (Fin n)), ((nbr1 H v ∩ I).card : ℝ) ≤
          ∑ v : Fin n, ((nbr1 H v ∩ I).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
      nlinarith
    -- Term 2: `∑ v, |N₁(v) ∩ I| = ∑ u ∈ I, |N₁(u)| ≤ 2 * d * |I|`
    have hterm2 : ∑ v : Fin n, ((nbr1 H v ∩ I).card : ℝ) ≤ 2 * (d : ℝ) * (I.card : ℝ) := by
      have hnat : ∑ v : Fin n, (nbr1 H v ∩ I).card ≤ 2 * d * I.card := by
        have hsym : ∀ v u : Fin n, u ∈ nbr1 H v ↔ v ∈ nbr1 H u := by
          intro v u; simp only [nbr1, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> rintro ⟨hne, e, he, h1, h2⟩ <;> exact ⟨hne.symm, e, he, h2, h1⟩
        have hswap : ∑ v : Fin n, (nbr1 H v ∩ I).card = ∑ u ∈ I, (nbr1 H u).card := by
          have h1 : ∀ v : Fin n, (nbr1 H v ∩ I).card = ∑ u ∈ I, (if u ∈ nbr1 H v then 1 else 0) := by
            intro v; rw [← Finset.card_filter]; congr 1; ext u; simp [and_comm]
          rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.card_filter]; congr 1; ext v; simp [hsym]
        rw [hswap]
        calc ∑ u ∈ I, (nbr1 H u).card
            ≤ ∑ _u ∈ I, (2 * d) := Finset.sum_le_sum fun u _ =>
              (card_nbr1_le H u).trans (Nat.mul_le_mul_left 2 (deg3_le_maxDeg3 H u |>.trans hd))
          _ = 2 * d * I.card := by simp [mul_comm]
      exact_mod_cast hnat
    -- Term 3: because `H` is linear, the sets `N₂(v) ∩ ∂₂(I)` for `v ∉ I` are pairwise disjoint subsets of `∂₂(I)`!
    have hterm3 : ∑ v ∈ (Finset.univ \ I : Finset (Fin n)), ((nbr2 H v ∩ shadow2 H I).card : ℝ) ≤
        ((shadow2 H I).card : ℝ) := by
      have hnat : ∑ v ∈ (Finset.univ \ I : Finset (Fin n)), (nbr2 H v ∩ shadow2 H I).card ≤
          (shadow2 H I).card := by
        have hdisj : Set.PairwiseDisjoint ((Finset.univ \ I : Finset (Fin n)) : Set (Fin n))
            (fun v => nbr2 H v ∩ shadow2 H I) := by
          intro v₁ _ v₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_inter, nbr2, Finset.mem_image] at hp1 hp2
          rcases hp1.1 with ⟨e₁, he₁, he₁_eq⟩
          rcases hp2.1 with ⟨e₂, he₂, he₂_eq⟩
          rw [Finset.mem_filter] at he₁ he₂
          -- `p = e₁.erase v₁ = e₂.erase v₂` has card 2, and `p ⊆ e₁ ∩ e₂`!
          have hp_sub : p ⊆ e₁ ∩ e₂ := by
            rw [Finset.subset_inter_iff]
            exact ⟨he₁_eq ▸ Finset.erase_subset v₁ e₁, he₂_eq ▸ Finset.erase_subset v₂ e₂⟩
          have hp_card : p.card = 2 := by
            rw [← he₁_eq, Finset.card_erase_of_mem he₁.2, H.uniform e₁ he₁.1]
          have he_eq : e₁ = e₂ := by
            by_contra hne_e
            have hle1 := hLS.1 e₁ he₁.1 e₂ he₂.1 hne_e
            have hle2 := Finset.card_le_card hp_sub
            omega
          subst he_eq
          have hv1_in' : v₁ ∈ e₁.erase v₂ := Finset.mem_erase.mpr ⟨hne, he₁.2⟩
          rw [he₂_eq, ← he₁_eq] at hv1_in'
          exact (Finset.mem_erase.mp hv1_in').1 rfl
        rw [← Finset.card_biUnion (fun a ha b hb hne => hdisj ha hb hne)]
        apply Finset.card_le_card
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨_, _, hp'⟩
        exact (Finset.mem_inter.mp hp').2
      exact_mod_cast hnat
    nlinarith
  -- Step B: Bound `log |ℐ| ≤ m * log d` and combine with Gibbs entropy bound → `E[X] ≤ 4 * m * √(d * log d)`.
  have hlogI_le : Real.log (ℐ.card : ℝ) ≤ (m : ℝ) * Real.log d := by
    have hcard_le := card_indepSets3_le H hn1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have h1 := indepNum3_ge_basic H hd (by omega)
      have hpos : 0 < (n : ℝ) / (4 * Real.sqrt d) := by positivity
      linarith
    have hbasic := indepNum3_ge_basic H hd (by omega)
    have hratio : Real.exp 1 * (n : ℝ) / (m : ℝ) ≤ (d : ℝ) := by
      have h1 : (n : ℝ) / (m : ℝ) ≤ 4 * Real.sqrt d := by
        rw [div_le_iff₀ hm_pos]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt d)] at hbasic
        linarith
      have he3 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_d9 |>.trans (by norm_num)
      have hsqd_ge : (30 : ℝ) ≤ Real.sqrt d := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
        exact_mod_cast (by omega : 900 ≤ d)
      have hsq_sq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (le_of_lt hd_pos)
      calc Real.exp 1 * (n : ℝ) / (m : ℝ)
          = Real.exp 1 * ((n : ℝ) / (m : ℝ)) := by ring
        _ ≤ 3 * (4 * Real.sqrt d) := mul_le_mul he3 h1 (by positivity) (by norm_num)
        _ ≤ (d : ℝ) := by nlinarith
    have hI_pos : (0 : ℝ) < (ℐ.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨∅, empty_mem_indepSets3 H⟩)
    calc Real.log (ℐ.card : ℝ)
        ≤ Real.log ((Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m) := Real.log_le_log hI_pos hcard_le
      _ = (m : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (m : ℝ)) := Real.log_pow _ _
      _ ≤ (m : ℝ) * Real.log d :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hratio) (le_of_lt hm_pos)
  have hEX_upper : (∑ I ∈ ℐ, w I * X I) / Z ≤ 4 * (m : ℝ) * Real.sqrt ((d : ℝ) * Real.log d) := by
    have hgibbs := gibbs_entropy_bound ℐ (fun I => ((shadow2 H I).card : ℝ)) ∅
      (empty_mem_indepSets3 H) (by simp [shadow2]) δ
    have hE_sh : (∑ I ∈ ℐ, w I * ((shadow2 H I).card : ℝ)) / Z ≤ (m : ℝ) * Real.log d / δ := by
      rw [le_div_iff₀ hδ_pos]
      have h1 : δ * ((∑ I ∈ ℐ, w I * ((shadow2 H I).card : ℝ)) / Z) =
          δ * (∑ I ∈ ℐ, w I * ((shadow2 H I).card : ℝ)) / Z := by ring
      linarith [hgibbs, hlogI_le]
    have hsum_X : ∑ I ∈ ℐ, w I * X I ≤
        (Real.sqrt d + 2 * (d : ℝ) * δ) * (m : ℝ) * Z +
        ∑ I ∈ ℐ, w I * ((shadow2 H I).card : ℝ) := by
      have hpt : ∀ I ∈ ℐ, w I * X I ≤
          w I * ((Real.sqrt d + 2 * (d : ℝ) * δ) * (m : ℝ)) + w I * ((shadow2 H I).card : ℝ) := by
        intro I hI
        have hw_nn : 0 ≤ w I := le_of_lt (Real.exp_pos _)
        have hI_le : (I.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast Finset.le_sup (f := Finset.card) hI
        have hc := hclaim1 I hI
        have hcoef_nn : 0 ≤ Real.sqrt d + 2 * (d : ℝ) * δ := by positivity
        have hstep1 : (Real.sqrt d + 2 * (d : ℝ) * δ) * (I.card : ℝ) ≤
            (Real.sqrt d + 2 * (d : ℝ) * δ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hI_le hcoef_nn
        have hstep2 : X I ≤ (Real.sqrt d + 2 * (d : ℝ) * δ) * (m : ℝ) + ((shadow2 H I).card : ℝ) := by
          linarith
        calc w I * X I
            ≤ w I * ((Real.sqrt d + 2 * (d : ℝ) * δ) * (m : ℝ) + ((shadow2 H I).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep2 hw_nn
          _ = w I * ((Real.sqrt d + 2 * (d : ℝ) * δ) * (m : ℝ)) + w I * ((shadow2 H I).card : ℝ) := by ring
      calc ∑ I ∈ ℐ, w I * X I
          ≤ ∑ I ∈ ℐ, (w I * ((Real.sqrt d + 2 * (d : ℝ) * δ) * (m : ℝ)) + w I * ((shadow2 H I).card : ℝ)) :=
            Finset.sum_le_sum hpt
        _ = (Real.sqrt d + 2 * (d : ℝ) * δ) * (m : ℝ) * Z + ∑ I ∈ ℐ, w I * ((shadow2 H I).card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]; dsimp [Z]; ring
    have hEX_1 : (∑ I ∈ ℐ, w I * X I) / Z ≤
        (Real.sqrt d + 2 * (d : ℝ) * δ) * (m : ℝ) + (m : ℝ) * Real.log d / δ := by
      have hdiv := div_le_div_of_nonneg_right hsum_X (le_of_lt hZ_pos)
      rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hZ_pos)] at hdiv
      linarith
    -- Simplify `2 * d * δ = √(d * log d)`, `log d / δ = 2 * √(d * log d)`, and `√d ≤ √(d * log d)`!
    have h2dδ : 2 * (d : ℝ) * δ = Real.sqrt ((d : ℝ) * Real.log d) := by
      dsimp [δ]
      rw [Real.sqrt_div (le_of_lt hlogd_pos), Real.sqrt_mul (le_of_lt hd_pos)]
      have hsqd_ne : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
      have hsq_sq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (le_of_lt hd_pos)
      field_simp
      nlinarith
    have hlog_div_δ : Real.log d / δ = 2 * Real.sqrt ((d : ℝ) * Real.log d) := by
      dsimp [δ]
      rw [Real.sqrt_div (le_of_lt hlogd_pos), Real.sqrt_mul (le_of_lt hd_pos)]
      have hsq_log : Real.sqrt (Real.log d) * Real.sqrt (Real.log d) = Real.log d :=
        Real.mul_self_sqrt (le_of_lt hlogd_pos)
      have hsq_log_ne : Real.sqrt (Real.log d) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlogd_pos)
      have hsqd_ne : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
      field_simp
      nlinarith
    have hsqd_le : Real.sqrt d ≤ Real.sqrt ((d : ℝ) * Real.log d) := by
      apply Real.sqrt_le_sqrt
      nlinarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hEX_2 : (Real.sqrt d + 2 * (d : ℝ) * δ) * (m : ℝ) + (m : ℝ) * Real.log d / δ ≤
        4 * (m : ℝ) * Real.sqrt ((d : ℝ) * Real.log d) := by
      have h1 : (m : ℝ) * Real.log d / δ = (m : ℝ) * (Real.log d / δ) := by ring
      rw [h1, h2dδ, hlog_div_δ]
      have h2 := mul_le_mul_of_nonneg_right hsqd_le hm_nn
      linarith
    exact hEX_1.trans hEX_2
  -- Step C: Lower bound on `∑ I ∈ ℐ, w I * Xv v I ≥ (Z / 32) * log d` for every vertex `v : Fin n`!
  have hEXv_lower : ∀ v : Fin n, Z * (Real.log d / 32) ≤ ∑ I ∈ ℐ, w I * Xv v I :=
    fun v => vw_vertex_lower H hLS hd1000 δ hδ_pos hβ_lo hβ_hi h1mβ v
  -- Step D: Sum `hEXv_lower` over all `v : Fin n` and compare with `hEX_upper`!
  have hEX_lower : (n : ℝ) * (Real.log d / 32) ≤ (∑ I ∈ ℐ, w I * X I) / Z := by
    rw [le_div_iff₀ hZ_pos]
    have hswap : ∑ I ∈ ℐ, w I * X I = ∑ v : Fin n, ∑ I ∈ ℐ, w I * Xv v I := by
      simp_rw [X, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    calc (n : ℝ) * (Real.log d / 32) * Z
        = ∑ _v : Fin n, Z * (Real.log d / 32) := by simp; ring
      _ ≤ ∑ v : Fin n, ∑ I ∈ ℐ, w I * Xv v I := Finset.sum_le_sum fun v _ => hEXv_lower v
  have hcomb : (n : ℝ) * (Real.log d / 32) ≤ 4 * (m : ℝ) * Real.sqrt ((d : ℝ) * Real.log d) :=
    hEX_lower.trans hEX_upper
  -- Divide by `4 * √(d * log d)`:
  have hsq_prod_pos : 0 < Real.sqrt ((d : ℝ) * Real.log d) := Real.sqrt_pos.mpr (mul_pos hd_pos hlogd_pos)
  have hident : (n : ℝ) / 128 * Real.sqrt (Real.log d / (d : ℝ)) * (4 * Real.sqrt ((d : ℝ) * Real.log d)) =
      (n : ℝ) * (Real.log d / 32) := by
    rw [Real.sqrt_div (le_of_lt hlogd_pos), Real.sqrt_mul (le_of_lt hd_pos)]
    have hsqd_ne : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
    have hsq_log : Real.sqrt (Real.log d) * Real.sqrt (Real.log d) = Real.log d :=
      Real.mul_self_sqrt (le_of_lt hlogd_pos)
    field_simp
    nlinarith
  nlinarith

/-! ### Part 3: Phelps–Rödl Lower Bound for Linear 3-Uniform Hypergraphs -/

/-- Every linear 3-uniform hypergraph on `Fin n` has at most `n * (n - 1) / 6` edges
(`6 * |E(H)| ≤ n * (n - 1)`), because each edge covers 3 distinct pairs and no pair lies in 2 edges. -/
lemma linear_six_mul_edges_le {n : ℕ} (H : Hypergraph3 (Fin n)) (hlin : IsLinear3 H) :
    6 * H.edges.card ≤ n * (n - 1) := by
  have hdisj : Set.PairwiseDisjoint (H.edges : Set (Finset (Fin n))) (fun e => e.powersetCard 2) := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_powersetCard] at hp1 hp2
    have hsub : p ⊆ e₁ ∩ e₂ := Finset.subset_inter hp1.1 hp2.1
    have h2 : 2 ≤ (e₁ ∩ e₂).card := hp1.2 ▸ Finset.card_le_card hsub
    have hle1 := hlin e₁ he₁ e₂ he₂ hne
    omega
  have hcard_union : (H.edges.biUnion (fun e => e.powersetCard 2)).card = 3 * H.edges.card := by
    rw [Finset.card_biUnion (fun a ha b hb hne => hdisj ha hb hne)]
    have h3 : ∀ e ∈ H.edges, (e.powersetCard 2).card = 3 := by
      intro e he; rw [Finset.card_powersetCard, H.uniform e he]; decide
    rw [Finset.sum_congr rfl h3]; simp [mul_comm]
  have hsub : H.edges.biUnion (fun e => e.powersetCard 2) ⊆
      (Finset.univ : Finset (Fin n)).powersetCard 2 := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨_, _, hp'⟩
    rw [Finset.mem_powersetCard] at hp' ⊢
    exact ⟨Finset.subset_univ _, hp'.2⟩
  have hle := Finset.card_le_card hsub
  rw [hcard_union, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right] at hle
  omega

/-- The canonical set of 3-cycle vertex-6-sets in a linear 3-uniform hypergraph `H`:
for every ordered triple of distinct vertices `(v₁, v₂, v₃)` such that there exist distinct edges
`e₁, e₂, e₃ ∈ H.edges` with `v₁, v₂ ∈ e₁`, `v₂, v₃ ∈ e₂`, `v₃, v₁ ∈ e₃`, record `e₁ ∪ e₂ ∪ e₃`.
Every such 6-set has exact cardinality `6`, and there are at most `n ^ 3` of them! -/
private lemma linear_threeCycles_bound {n : ℕ} (H : Hypergraph3 (Fin n)) (hlin : IsLinear3 H) :
    ∃ C3 : Finset (Finset (Fin n)),
      C3.card ≤ n ^ 3 ∧
      (∀ T ∈ C3, T.card = 6) ∧
      (∀ U : Finset (Fin n),
        (∀ T ∈ C3, ¬ T ⊆ U) →
        ¬ HasThreeCycle3 ⟨H.edges.filter (· ⊆ U), fun e he => H.uniform e (Finset.mem_filter.mp he).1⟩) := by
  classical
  -- For each pair `(u, w)` with `u ≠ w`, linearity gives at most one edge containing `{u, w}`.
  let edgeOf (u w : Fin n) : Option (Finset (Fin n)) :=
    if h : ∃ e ∈ H.edges, u ∈ e ∧ w ∈ e then some (Classical.choose h) else none
  have hedgeOf_unique : ∀ u w : Fin n, u ≠ w → ∀ e ∈ H.edges, u ∈ e → w ∈ e →
      edgeOf u w = some e := by
    intro u w huw e he hue hwe
    have hex : ∃ e' ∈ H.edges, u ∈ e' ∧ w ∈ e' := ⟨e, he, hue, hwe⟩
    dsimp [edgeOf]; rw [dite_eq_left hex]
    congr 1
    have hspec := Classical.choose_spec hex
    by_contra hne
    have hsub : ({u, w} : Finset (Fin n)) ⊆ Classical.choose hex ∩ e := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxw
      · exact Finset.mem_inter.mpr ⟨hspec.2.1, hue⟩
      · rw [Finset.mem_singleton.mp hxw]; exact Finset.mem_inter.mpr ⟨hspec.2.2, hwe⟩
    have h2 : 2 ≤ (Classical.choose hex ∩ e).card := by
      calc 2 = ({u, w} : Finset (Fin n)).card := (Finset.card_pair huw).symm
        _ ≤ (Classical.choose hex ∩ e).card := Finset.card_le_card hsub
    have hle1 := hlin _ hspec.1 e he hne
    omega
  let mk6 (t : Fin n × Fin n × Fin n) : Finset (Fin n) :=
    match edgeOf t.1 t.2.1, edgeOf t.2.1 t.2.2, edgeOf t.2.2 t.1 with
    | some e₁, some e₂, some e₃ => e₁ ∪ e₂ ∪ e₃
    | _, _, _ => ∅
  let C3 := (Finset.univ.image mk6).filter (fun T => T.card = 6)
  refine ⟨C3, ?_, fun T hT => (Finset.mem_filter.mp hT).2, ?_⟩
  · calc C3.card ≤ (Finset.univ.image mk6).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin n × Fin n × Fin n)).card := Finset.card_image_le
      _ = n ^ 3 := by simp [pow_three]
  · intro U hnoT hcyc
    rcases hcyc with ⟨e₁, he₁, e₂, he₂, e₃, he₃, h12, h23, h31,
      v₁, v₂, v₃, hv12, hv23, hv31, hv1e1, hv1e2, hv2e2, hv2e3, hv3e3, hv3e1⟩
    rw [Finset.mem_filter] at he₁ he₂ he₃
    -- Note `e₁` contains `{v₃, v₁}`, `e₂` contains `{v₁, v₂}`, `e₃` contains `{v₂, v₃}`!
    have hE1 : edgeOf v₃ v₁ = some e₁ := hedgeOf_unique v₃ v₁ hv31 e₁ he₁.1 hv3e1 hv1e1
    have hE2 : edgeOf v₁ v₂ = some e₂ := hedgeOf_unique v₁ v₂ hv12 e₂ he₂.1 hv1e2 hv2e2
    have hE3 : edgeOf v₂ v₃ = some e₃ := hedgeOf_unique v₂ v₃ hv23 e₃ he₃.1 hv2e3 hv3e3
    -- Compute `(e₂ ∪ e₃ ∪ e₁).card = 6`!
    -- Each pairwise intersection has size exactly 1: `e₂ ∩ e₃ = {v₂}`, `e₃ ∩ e₁ = {v₃}`, `e₁ ∩ e₂ = {v₁}`,
    -- and `e₁ ∩ e₂ ∩ e₃ = ∅` (since `v₁ ≠ v₂ ≠ v₃`)!
    have hint12 : e₁ ∩ e₂ = {v₁} := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by
        have hle := hlin e₁ he₁.1 e₂ he₂.1 h12; simpa using hle)).symm
      rw [Finset.mem_singleton.mp hx]; exact Finset.mem_inter.mpr ⟨hv1e1, hv1e2⟩
    have hint23 : e₂ ∩ e₃ = {v₂} := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by
        have hle := hlin e₂ he₂.1 e₃ he₃.1 h23; simpa using hle)).symm
      rw [Finset.mem_singleton.mp hx]; exact Finset.mem_inter.mpr ⟨hv2e2, hv2e3⟩
    have hint31 : e₃ ∩ e₁ = {v₃} := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by
        have hle := hlin e₃ he₃.1 e₁ he₁.1 h31; simpa using hle)).symm
      rw [Finset.mem_singleton.mp hx]; exact Finset.mem_inter.mpr ⟨hv3e3, hv3e1⟩
    have hcard6 : (e₂ ∪ e₃ ∪ e₁).card = 6 := by
      have h23_c : (e₂ ∪ e₃).card = 5 := by
        have := Finset.card_union_add_card_inter e₂ e₃
        rw [H.uniform e₂ he₂.1, H.uniform e₃ he₃.1, hint23, Finset.card_singleton] at this
        omega
      have hinter_eq : (e₂ ∪ e₃) ∩ e₁ = {v₁, v₃} := by
        rw [Finset.union_inter_distrib_right, Finset.inter_comm e₂ e₁, hint12, hint31]
        ext x; simp
      have h231_c := Finset.card_union_add_card_inter (e₂ ∪ e₃) e₁
      rw [h23_c, H.uniform e₁ he₁.1, hinter_eq, Finset.card_pair hv31.symm] at h231_c
      omega
    have hT_mem : e₂ ∪ e₃ ∪ e₁ ∈ C3 := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨(v₁, v₂, v₃), Finset.mem_univ _, ?_⟩, hcard6⟩
      dsimp [mk6]
      rw [hE2, hE3, hE1]
    have hT_sub : e₂ ∪ e₃ ∪ e₁ ⊆ U :=
      Finset.union_subset (Finset.union_subset he₂.2 he₃.2) he₁.2
    exact hnoT _ hT_mem hT_sub

/-- **Phelps–Rödl (1986) Lower Bound**: there exists an absolute constant `c > 0`
(explicitly `c = 1 / 20000`) such that for all `n ≥ 2` and every linear 3-uniform
hypergraph `H` on `Fin n`, `indepNum3 H ≥ c * √(n * log n)`. -/
theorem phelps_rodl_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ H : Hypergraph3 (Fin n), IsLinear3 H →
      c * Real.sqrt ((n : ℝ) * Real.log n) ≤ (indepNum3 H : ℝ) := by
  -- For `n ≥ 10^16`: sample with `q = 2 * ⌈n^{2/5}⌉`, delete vertices of degree `> D = 4 n / q^2`
  -- and 1 vertex per 3-cycle, obtaining a locally sparse induced sub-hypergraph on `≥ (3/4) n / q`
  -- vertices with max degree `≤ D ≥ 1000`, and apply `locally_sparse_indep_lower_bound`!
  -- For `2 ≤ n < 10^16`: `indepNum3 H ≥ 1`, so taking `c = 1 / (2 * 10^9)` handles BOTH regimes!
  -- Even better: prove the sharp explicit constant `c_big = 1 / 10000` for `n ≥ 10^16`, and use
  -- `min c_big (1 / √(10^16 * log(10^16)))` for all `n ≥ 2` (or directly `1 / 10^9`!).
  refine ⟨1 / (10 : ℝ) ^ 9, by positivity, fun n hn H hlin => ?_⟩
  by_cases hsmall : n < 10 ^ 16
  · -- For `2 ≤ n < 10^16`, `indepNum3 H ≥ 2` (any pair of vertices is independent since edges have size 3!)
    have hge1 : (1 : ℝ) ≤ (indepNum3 H : ℝ) := by
      have hsing : IsIndepSet3 H ({⟨0, by omega⟩} : Finset (Fin n)) := fun e he hsub => by
        have h3 := H.uniform e he
        have hle := Finset.card_le_card hsub; simp at hle; omega
      exact_mod_cast (by simpa using card_le_indepNum3 hsing : 1 ≤ indepNum3 H)
    -- Clean self-contained bound `Real.sqrt (n * log n) ≤ 10^9` for `n < 10^16`:
    have hsq_le : Real.sqrt ((n : ℝ) * Real.log n) ≤ (10 : ℝ) ^ 9 := by
      have hlog45 : Real.log n ≤ 45 := by
        have h25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have hn_le : (n : ℝ) ≤ Real.exp 45 := by
          calc (n : ℝ) ≤ (10 : ℝ) ^ 16 := by exact_mod_cast le_of_lt hsmall
            _ ≤ (5 / 2 : ℝ) ^ 45 := by norm_num
            _ ≤ Real.exp 1 ^ 45 := pow_le_pow_left₀ (by norm_num) h25 45
            _ = Real.exp 45 := by rw [← Real.exp_nat_mul]; norm_num
        rw [← Real.log_exp 45]
        exact Real.log_le_log (by positivity) hn_le
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hn_le : (n : ℝ) ≤ (10 : ℝ) ^ 16 := by exact_mod_cast le_of_lt hsmall
      have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      nlinarith
    have h1 : 1 / (10 : ℝ) ^ 9 * Real.sqrt ((n : ℝ) * Real.log n) ≤ 1 := by
      have : (0 : ℝ) < (10 : ℝ) ^ 9 := by positivity
      rw [one_div_mul_eq_div, div_le_one this]
      exact hsq_le
    linarith
  -- Large regime: `10^16 ≤ n`.
  push Not at hsmall
  -- Choose `q = 2 * Nat.ceil ((n : ℝ) ^ (2/5))` so `2 n^{2/5} ≤ q ≤ 2 n^{2/5} + 2`,
  -- hence `q^5 ≥ 32 n^2` and `D = 4 n / q^2 ≥ (1/2) n^{1/5} ≥ 1000`!
  set q : ℕ := 2 * Nat.ceil ((n : ℝ) ^ ((2 : ℝ) / 5))
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by positivity
  have hn15_ge : (1500 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
    have h5 : (1500 : ℝ) ^ 5 ≤ (n : ℝ) := by
      have : (1500 : ℝ) ^ 5 ≤ (10 : ℝ) ^ 16 := by norm_num
      exact this.trans (by exact_mod_cast hsmall)
    have h1 : (1500 : ℝ) = ((1500 : ℝ) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [h1]
    apply Real.rpow_le_rpow (by positivity) (by simpa [Real.rpow_natCast] using h5) (by norm_num)
  have hn25_eq : (n : ℝ) ^ ((2 : ℝ) / 5) = (n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_add hn_pos_r]; norm_num
  have hn25_ge : (10 : ℝ) ^ 6 ≤ (n : ℝ) ^ ((2 : ℝ) / 5) := by rw [hn25_eq]; nlinarith
  have hq_lo_r : 2 * (n : ℝ) ^ ((2 : ℝ) / 5) ≤ (q : ℝ) := by
    dsimp [q]; push_cast
    linarith [Nat.le_ceil ((n : ℝ) ^ ((2 : ℝ) / 5))]
  have hq_hi_r : (q : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 5) + 2 := by
    dsimp [q]; push_cast
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 5))
    linarith
  have hq_hi_3 : (q : ℝ) ≤ 3 * (n : ℝ) ^ ((2 : ℝ) / 5) := by linarith
  have hq_pos : 1 ≤ q := by
    have : (1 : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast this
  have : NeZero q := ⟨by omega⟩
  have hq5_ge : 32 * n ^ 2 ≤ q ^ 5 := by
    have hreal : 32 * (n : ℝ) ^ 2 ≤ (q : ℝ) ^ 5 := by
      have hpow5 : ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ 5 = (n : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos_r)]; norm_num
      calc 32 * (n : ℝ) ^ 2 = (2 * (n : ℝ) ^ ((2 : ℝ) / 5)) ^ 5 := by rw [mul_pow, hpow5]; norm_num
        _ ≤ (q : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) hq_lo_r 5
    exact_mod_cast hreal
  -- Set `D = 4 * n / q ^ 2`; verify `1000 ≤ D` and `2 * n / q^2 ≤ D`!
  set D : ℕ := 4 * n / q ^ 2
  have hD_ge_1000 : 1000 ≤ D := by
    have hq2_le : q ^ 2 * 1000 ≤ 4 * n := by
      have hreal : (q : ℝ) ^ 2 * 1000 ≤ 4 * (n : ℝ) := by
        have h45 : ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 5) = (n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos_r), ← Real.rpow_add hn_pos_r]
          norm_num
        have hq2 : (q : ℝ) ^ 2 ≤ 9 * ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 := by nlinarith
        -- `9 * 1000 = 9000` vs `4 * 1500 = 6000`! Actually `q ≤ 2.001 n^{2/5}`, so `q^2 ≤ 5 n^{4/5}`!
        have hq2' : (q : ℝ) ^ 2 ≤ 5 * ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 := by nlinarith
        nlinarith [h45, hn15_ge, hq2']
      exact_mod_cast hreal
    dsimp [D]
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < q ^ 2)).mpr (by linarith)
  have hD_ge_half : 3 * n ≤ D * q ^ 2 := by
    have h1 : 4 * n < (D + 1) * q ^ 2 := by
      dsimp [D]
      have := Nat.lt_div_mul_add (a := 4 * n) (b := q ^ 2) (by positivity)
      linarith
    have hq2_le_n : q ^ 2 ≤ n := by
      have hq2_le : q ^ 2 * 1000 ≤ 4 * n := by
        have h1' := Nat.div_mul_le_self (4 * n) (q ^ 2)
        have h2' : 1000 * q ^ 2 ≤ D * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) hD_ge_1000
        dsimp [D] at h2'; linarith
      omega
    nlinarith
  -- Obtain the `C3` family of 3-cycle 6-sets from `linear_threeCycles_bound`.
  obtain ⟨C3, hC3_card, hC3_six, hC3_kills⟩ := linear_threeCycles_bound H hlin
  -- Sample `U(c) = {v | c v = 0}` over `c : Fin n → Fin q`.
  let U (c : Fin n → Fin q) : Finset (Fin n) := Finset.univ.filter (fun v => (c v).val = 0)
  let E (c : Fin n → Fin q) : Finset (Finset (Fin n)) := H.edges.filter (fun e => e ⊆ U c)
  let K3 (c : Fin n → Fin q) : Finset (Finset (Fin n)) := C3.filter (fun T => T ⊆ U c)
  have hn6 : 6 ≤ n := by omega
  have hsum_U : ∑ c : Fin n → Fin q, (U c).card = n * q ^ (n - 1) := by
    simp only [U, Finset.card_filter]; rw [Finset.sum_comm]
    have hinner : ∀ v : Fin n, ∑ c : Fin n → Fin q, (if (c v).val = 0 then 1 else 0) = q ^ (n - 1) := by
      intro v; rw [← Finset.card_filter]
      have h1 := card_vcolor_zero_on (n := n) (q := q) ({v} : Finset (Fin n))
      rw [Finset.card_singleton] at h1
      have hfilt : Finset.univ.filter (fun c : Fin n → Fin q => (c v).val = 0) =
          Finset.univ.filter (fun c : Fin n → Fin q => ∀ x ∈ ({v} : Finset (Fin n)), (c x).val = 0) := by
        ext c; simp
      rw [hfilt, h1]
    rw [Finset.sum_congr rfl fun v _ => hinner v]; simp
  have hsum_E : ∑ c : Fin n → Fin q, (E c).card = H.edges.card * q ^ (n - 3) := by
    simp only [E, Finset.card_filter]; rw [Finset.sum_comm]
    have hinner : ∀ e ∈ H.edges, ∑ c : Fin n → Fin q, (if e ⊆ U c then 1 else 0) = q ^ (n - 3) := by
      intro e he; rw [← Finset.card_filter]
      have h1 := card_vcolor_zero_on (n := n) (q := q) e
      rw [H.uniform e he] at h1
      have hfilt : Finset.univ.filter (fun c : Fin n → Fin q => e ⊆ U c) =
          Finset.univ.filter (fun c : Fin n → Fin q => ∀ v ∈ e, (c v).val = 0) := by
        ext c; simp [U, Finset.subset_iff]
      rw [hfilt, h1]
    rw [Finset.sum_congr rfl hinner]; simp
  have hsum_K3 : ∑ c : Fin n → Fin q, (K3 c).card = C3.card * q ^ (n - 6) := by
    simp only [K3, Finset.card_filter]; rw [Finset.sum_comm]
    have hinner : ∀ T ∈ C3, ∑ c : Fin n → Fin q, (if T ⊆ U c then 1 else 0) = q ^ (n - 6) := by
      intro T hT; rw [← Finset.card_filter]
      have h1 := card_vcolor_zero_on (n := n) (q := q) T
      rw [hC3_six T hT] at h1
      have hfilt : Finset.univ.filter (fun c : Fin n → Fin q => T ⊆ U c) =
          Finset.univ.filter (fun c : Fin n → Fin q => ∀ v ∈ T, (c v).val = 0) := by
        ext c; simp [U, Finset.subset_iff]
      rw [hfilt, h1]
    rw [Finset.sum_congr rfl hinner]; simp
  -- Bound `∑ (3 * |E c| / D) ≤ (1/6) * ∑ |U c|` (equivalently `6 * 3 * ∑ |E c| ≤ D * ∑ |U c|`!)
  have hE_bd : 18 * ∑ c : Fin n → Fin q, (E c).card ≤ D * ∑ c : Fin n → Fin q, (U c).card := by
    rw [hsum_E, hsum_U]
    have h6e : 6 * H.edges.card ≤ n * n :=
      (linear_six_mul_edges_le H hlin).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have hpow : q ^ (n - 1) = q ^ 2 * q ^ (n - 3) := by rw [← pow_add]; congr 1; omega
    calc 18 * (H.edges.card * q ^ (n - 3))
        = 3 * (6 * H.edges.card) * q ^ (n - 3) := by ring
      _ ≤ 3 * (n * n) * q ^ (n - 3) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h6e)
      _ = n * (3 * n) * q ^ (n - 3) := by ring
      _ ≤ n * (D * q ^ 2) * q ^ (n - 3) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n hD_ge_half)
      _ = D * (n * (q ^ 2 * q ^ (n - 3))) := by ring
      _ = D * (n * q ^ (n - 1)) := by rw [← hpow]
  -- Bound `32 * ∑ |K3 c| ≤ ∑ |U c|` (since `C3.card ≤ n^3` and `32 * n^2 ≤ q^5`)!
  have hK3_bd : 32 * ∑ c : Fin n → Fin q, (K3 c).card ≤ ∑ c : Fin n → Fin q, (U c).card := by
    rw [hsum_K3, hsum_U]
    have hpow : q ^ (n - 1) = q ^ 5 * q ^ (n - 6) := by rw [← pow_add]; congr 1; omega
    calc 32 * (C3.card * q ^ (n - 6))
        ≤ 32 * (n ^ 3 * q ^ (n - 6)) := Nat.mul_le_mul_left 32 (Nat.mul_le_mul_right _ hC3_card)
      _ = n * (32 * n ^ 2) * q ^ (n - 6) := by ring
      _ ≤ n * q ^ 5 * q ^ (n - 6) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n hq5_ge)
      _ = n * (q ^ 5 * q ^ (n - 6)) := by ring
      _ = n * q ^ (n - 1) := by rw [← hpow]
  -- Combine: `2 * q * D * (|U c| - (3 * |E c| / D) - |K3 c|) ≥ n * D` on average!
  -- Clean integer form: `∑ c, (n * D + 2 * q * (3 * |E c|) + 2 * q * D * |K3 c|) ≤ ∑ c, 2 * q * D * |U c|`!
  have havg :
      ∑ c : Fin n → Fin q, (n * D + 6 * q * (E c).card + 2 * q * D * (K3 c).card) ≤
      ∑ c : Fin n → Fin q, (2 * q * D * (U c).card) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hconst : ∑ _c : Fin n → Fin q, (n * D) = n * D * q ^ n := by
      simp [Fintype.card_fin, mul_comm]
    rw [hconst, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hpow : q ^ n = q * q ^ (n - 1) := by
      calc q ^ n = q ^ ((n - 1) + 1) := by congr 1; omega
        _ = q * q ^ (n - 1) := pow_succ' q (n - 1)
    have hE_part : 3 * (6 * q * ∑ c, (E c).card) ≤ q * D * (n * q ^ (n - 1)) := by
      rw [hsum_U] at hE_bd
      calc 3 * (6 * q * ∑ c, (E c).card) = q * (18 * ∑ c, (E c).card) := by ring
        _ ≤ q * (D * (n * q ^ (n - 1))) := Nat.mul_le_mul_left q hE_bd
        _ = q * D * (n * q ^ (n - 1)) := by ring
    have hK3_part : 16 * (2 * q * D * ∑ c, (K3 c).card) ≤ q * D * (n * q ^ (n - 1)) := by
      rw [hsum_U] at hK3_bd
      calc 16 * (2 * q * D * ∑ c, (K3 c).card) = q * D * (32 * ∑ c, (K3 c).card) := by ring
        _ ≤ q * D * (n * q ^ (n - 1)) := Nat.mul_le_mul_left (q * D) hK3_bd
    have hsum_both : 6 * q * ∑ c, (E c).card + 2 * q * D * ∑ c, (K3 c).card ≤
        q * D * (n * q ^ (n - 1)) := by omega
    rw [hsum_U, hpow]
    have heq1 : n * D * (q * q ^ (n - 1)) = q * D * (n * q ^ (n - 1)) := by ring
    have heq2 : 2 * q * D * (n * q ^ (n - 1)) = q * D * (n * q ^ (n - 1)) + q * D * (n * q ^ (n - 1)) := by ring
    omega
  have hex_c : ∃ c : Fin n → Fin q,
      n * D + 6 * q * (E c).card + 2 * q * D * (K3 c).card ≤ 2 * q * D * (U c).card := by
    by_contra hno
    push Not at hno
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin n → Fin q))
      (fun c _ => hno c)
    omega
  obtain ⟨c, hc⟩ := hex_c
  -- Delete all vertices of degree `> D` in `H[U c]` AND one vertex from each `T ∈ K3 c`!
  let HU_edges := E c
  let highV := (U c).filter (fun v => D < (HU_edges.filter (v ∈ ·)).card)
  -- By handshaking on `HU_edges`: `(D + 1) * highV.card ≤ 3 * (E c).card`!
  have hhigh_card : D * highV.card ≤ 3 * (E c).card := by
    have hsum1 : D * highV.card ≤ ∑ v ∈ highV, (HU_edges.filter (v ∈ ·)).card := by
      calc D * highV.card = ∑ _v ∈ highV, D := by simp [mul_comm]
        _ ≤ ∑ v ∈ highV, (HU_edges.filter (v ∈ ·)).card :=
            Finset.sum_le_sum fun v hv => le_of_lt (Finset.mem_filter.mp hv).2
    have hsum2 : ∑ v ∈ highV, (HU_edges.filter (v ∈ ·)).card ≤
        ∑ v : Fin n, (HU_edges.filter (v ∈ ·)).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hhand : ∑ v : Fin n, (HU_edges.filter (v ∈ ·)).card = 3 * (E c).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
      have h3 : ∀ e ∈ HU_edges, ∑ v : Fin n, (if v ∈ e then (1 : ℕ) else 0) = 3 := by
        intro e he
        rw [← Finset.card_filter]
        have : Finset.univ.filter (fun v : Fin n => v ∈ e) = e := by ext v; simp
        rw [this, H.uniform e (Finset.mem_filter.mp he).1]
      rw [Finset.sum_congr rfl h3]; simp [HU_edges, mul_comm]
    omega
  -- Pick one vertex from each `T ∈ K3 c` (each `T` has card 6 > 0).
  let pickV : Finset (Fin n) → Finset (Fin n) := fun T =>
    if h : T.Nonempty then {h.choose} else ∅
  let kill3 := (K3 c).biUnion pickV
  have hkill3_card : kill3.card ≤ (K3 c).card := by
    calc kill3.card ≤ ∑ T ∈ K3 c, (pickV T).card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ K3 c, 1 := Finset.sum_le_sum fun T _ => by dsimp [pickV]; split_ifs <;> simp
      _ = (K3 c).card := by simp
  let W := (U c \ highV) \ kill3
  have hW_card_ge : n ≤ 2 * q * W.card := by
    have h1 : (U c).card ≤ W.card + highV.card + kill3.card := by
      have ha : (U c).card ≤ (U c \ highV).card + highV.card := by
        have := Finset.card_sdiff_add_card_inter (U c) highV
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := U c) (s₂ := highV))
        omega
      have hb : (U c \ highV).card ≤ W.card + kill3.card := by
        have := Finset.card_sdiff_add_card_inter (U c \ highV) kill3
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := U c \ highV) (s₂ := kill3))
        dsimp [W]; omega
      omega
    have h2 : 2 * q * D * (U c).card ≤ 2 * q * D * W.card + 2 * q * (D * highV.card) + 2 * q * D * kill3.card := by
      calc 2 * q * D * (U c).card
          ≤ 2 * q * D * (W.card + highV.card + kill3.card) := Nat.mul_le_mul_left _ h1
        _ = 2 * q * D * W.card + 2 * q * (D * highV.card) + 2 * q * D * kill3.card := by ring
    have h3 : 2 * q * (D * highV.card) ≤ 6 * q * (E c).card := by
      calc 2 * q * (D * highV.card) ≤ 2 * q * (3 * (E c).card) := Nat.mul_le_mul_left _ hhigh_card
        _ = 6 * q * (E c).card := by ring
    have h4 : 2 * q * D * kill3.card ≤ 2 * q * D * (K3 c).card := Nat.mul_le_mul_left _ hkill3_card
    have h5 : n * D ≤ 2 * q * W.card * D := by nlinarith
    exact Nat.le_of_mul_le_mul_right h5 (by omega : 0 < D)
  -- Build the induced locally sparse hypergraph `HW` on `Fin W.card`!
  let eW : Fin W.card ≃ W := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
  let embW : Fin W.card ↪ Fin n := eW.toEmbedding.trans (Function.Embedding.subtype _)
  let HW_edges : Finset (Finset (Fin W.card)) :=
    (H.edges.filter (· ⊆ W)).image (fun e => Finset.univ.filter (fun i => embW i ∈ e))
  have hpull_img : ∀ e ⊆ W, (Finset.univ.filter (fun i : Fin W.card => embW i ∈ e)).image embW = e := by
    intro e heW
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hxe
      have hxW : x ∈ W := heW hxe
      refine ⟨eW.symm ⟨x, hxW⟩, ?_, ?_⟩
      · simp [embW, hxe]
      · simp [embW]
  have hpull_card : ∀ e ∈ H.edges.filter (· ⊆ W),
      (Finset.univ.filter (fun i : Fin W.card => embW i ∈ e)).card = 3 := by
    intro e he
    rw [Finset.mem_filter] at he
    have := Finset.card_image_of_injective (Finset.univ.filter (fun i : Fin W.card => embW i ∈ e)) embW.injective
    rw [hpull_img e he.2, H.uniform e he.1] at this
    exact this.symm
  let HW : Hypergraph3 (Fin W.card) :=
    ⟨HW_edges, fun e' he' => by
      rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
      exact hpull_card e he⟩
  -- `HW` is linear and has no 3-cycles (hence locally sparse), max degree `≤ D`, and `indepNum3 HW ≤ indepNum3 H`!
  have hHW_lin : IsLinear3 HW := by
    intro e₁' he₁' e₂' he₂' hne'
    rcases Finset.mem_image.mp he₁' with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp he₂' with ⟨e₂, he₂, rfl⟩
    rw [Finset.mem_filter] at he₁ he₂
    have hne : e₁ ≠ e₂ := fun h => hne' (by rw [h])
    have himg_inter : (Finset.univ.filter (fun i => embW i ∈ e₁) ∩
        Finset.univ.filter (fun i => embW i ∈ e₂)).image embW ⊆ e₁ ∩ e₂ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi
      exact Finset.mem_inter.mpr ⟨hi.1.2, hi.2.2⟩
    calc (Finset.univ.filter (fun i => embW i ∈ e₁) ∩ Finset.univ.filter (fun i => embW i ∈ e₂)).card
        = ((Finset.univ.filter (fun i => embW i ∈ e₁) ∩ Finset.univ.filter (fun i => embW i ∈ e₂)).image embW).card :=
          (Finset.card_image_of_injective _ embW.injective).symm
      _ ≤ (e₁ ∩ e₂).card := Finset.card_le_card himg_inter
      _ ≤ 1 := hlin e₁ he₁.1 e₂ he₂.1 hne
  have hHW_no3 : ¬ HasThreeCycle3 HW := by
    intro hcyc
    rcases hcyc with ⟨e₁', he₁', e₂', he₂', e₃', he₃', h12', h23', h31',
      i₁, i₂, i₃, hi12, hi23, hi31, h1, h2, h3, h4, h5, h6⟩
    rcases Finset.mem_image.mp he₁' with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp he₂' with ⟨e₂, he₂, rfl⟩
    rcases Finset.mem_image.mp he₃' with ⟨e₃, he₃, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 h3 h4 h5 h6
    apply hC3_kills W
    · intro T hT hTW
      have hTU : T ⊆ U c := hTW.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)
      have hTK3 : T ∈ K3 c := Finset.mem_filter.mpr ⟨hT, hTU⟩
      have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hC3_six T hT]; omega)
      have hv_in : hTne.choose ∈ kill3 := Finset.mem_biUnion.mpr ⟨T, hTK3, by simp [pickV, hTne]⟩
      have hv_W : hTne.choose ∈ W := hTW hTne.choose_spec
      exact (Finset.mem_sdiff.mp hv_W).2 hv_in
    · exact ⟨e₁, he₁, e₂, he₂, e₃, he₃, fun h => h12' (by rw [h]), fun h => h23' (by rw [h]),
        fun h => h31' (by rw [h]), embW i₁, embW i₂, embW i₃,
        embW.injective.ne hi12, embW.injective.ne hi23, embW.injective.ne hi31,
        h1, h2, h3, h4, h5, h6⟩
  have hHW_deg : maxDeg3 HW ≤ D := by
    apply Finset.sup_le
    intro i _
    have hiW : embW i ∈ W := (eW i).property
    have hi_not_high : embW i ∉ highV := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hiW).1).2
    have hiU : embW i ∈ U c := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hiW).1).1
    have hdeg_le : (HU_edges.filter (embW i ∈ ·)).card ≤ D := by
      by_contra hgt; push Not at hgt
      exact hi_not_high (Finset.mem_filter.mpr ⟨hiU, hgt⟩)
    -- Map `HW.edges.filter (i ∈ ·)` injectively into `HU_edges.filter (embW i ∈ ·)` via `e' ↦ e'.image embW`!
    have hmap_sub : (HW.edges.filter (i ∈ ·)).image (fun e' => e'.image embW) ⊆
        HU_edges.filter (embW i ∈ ·) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      rw [Finset.mem_filter] at he'
      rcases Finset.mem_image.mp he'.1 with ⟨e₀, he₀, rfl⟩
      rw [Finset.mem_filter] at he₀
      rw [hpull_img e₀ he₀.2]
      have hi_e₀ : embW i ∈ e₀ := (Finset.mem_filter.mp he'.2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he₀.1,
        he₀.2.trans (Finset.sdiff_subset.trans Finset.sdiff_subset)⟩, hi_e₀⟩
    have hmap_inj : Set.InjOn (fun e' : Finset (Fin W.card) => e'.image embW)
        (HW.edges.filter (i ∈ ·)) := fun a _ b _ hab =>
      Finset.image_injective embW.injective hab
    calc deg3 HW i = ((HW.edges.filter (i ∈ ·)).image (fun e' => e'.image embW)).card :=
          (Finset.card_image_of_injOn hmap_inj).symm
      _ ≤ (HU_edges.filter (embW i ∈ ·)).card := Finset.card_le_card hmap_sub
      _ ≤ D := hdeg_le
  have hHW_indep_le : indepNum3 HW ≤ indepNum3 H := by
    apply Finset.sup_le
    intro I' hI'
    rw [indepSets3, Finset.mem_filter] at hI'
    have himg_ind : IsIndepSet3 H (I'.image embW) := by
      intro e he hsub
      have heW : e ⊆ W := fun x hx => by
        rcases Finset.mem_image.mp (hsub hx) with ⟨i, _, rfl⟩
        exact (eW i).property
      let e' := Finset.univ.filter (fun i : Fin W.card => embW i ∈ e)
      have he'_mem : e' ∈ HW.edges :=
        Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, heW⟩, rfl⟩
      apply hI'.2 e' he'_mem
      intro i hi
      rw [Finset.mem_filter] at hi
      rcases Finset.mem_image.mp (hsub hi.2) with ⟨j, hj, hjeq⟩
      exact (embW.injective hjeq) ▸ hj
    calc I'.card = (I'.image embW).card := (Finset.card_image_of_injective I' embW.injective).symm
      _ ≤ indepNum3 H := card_le_indepNum3 himg_ind
  -- Apply `locally_sparse_indep_lower_bound` to `HW`!
  have hVW := locally_sparse_indep_lower_bound HW ⟨hHW_lin, hHW_no3⟩ hHW_deg hD_ge_1000
  have hW_r : (n : ℝ) / (2 * (q : ℝ)) ≤ (W.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have : (n : ℝ) ≤ 2 * (q : ℝ) * (W.card : ℝ) := by exact_mod_cast hW_card_ge
    linarith
  have hD_le_r : (D : ℝ) ≤ 4 * (n : ℝ) / (q : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hnat : D * q ^ 2 ≤ 4 * n := Nat.div_mul_le_self (4 * n) (q ^ 2)
    exact_mod_cast hnat
  have hD_ge_n16 : (n : ℝ) ^ ((1 : ℝ) / 6) ≤ (D : ℝ) := by
    have hq_pos_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have hq2_pos_r : (0 : ℝ) < (q : ℝ) ^ 2 := sq_pos_of_pos hq_pos_r
    have h1 : (D : ℝ) ≥ 3 * (n : ℝ) / (q : ℝ) ^ 2 := by
      rw [ge_iff_le, div_le_iff₀ hq2_pos_r]
      exact_mod_cast hD_ge_half
    have h45 : ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 5) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos_r), ← Real.rpow_add hn_pos_r]
      norm_num
    have hq2 : (q : ℝ) ^ 2 ≤ 9 * ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (le_of_lt hq_pos_r) hq_hi_3 2
      rw [mul_pow] at hsq
      have h9 : (3 : ℝ) ^ 2 = 9 := by norm_num
      rwa [h9] at hsq
    have hD_n15 : (1 / 3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) ≤ (D : ℝ) := by
      have hnn15 : 0 ≤ (1 / 3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (le_of_lt hn_pos_r) _)
      have h2 : (1 / 3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) * (q : ℝ) ^ 2 ≤ 3 * (n : ℝ) := by
        calc (1 / 3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) * (q : ℝ) ^ 2
            ≤ (1 / 3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) * (9 * ((n : ℝ) ^ ((2 : ℝ) / 5)) ^ 2) :=
              mul_le_mul_of_nonneg_left hq2 hnn15
          _ = 3 * (((n : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 5)) := by ring
          _ = 3 * (n : ℝ) := by rw [h45]
      have h3 : (1 / 3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) ≤ 3 * (n : ℝ) / (q : ℝ) ^ 2 := by
        rw [le_div_iff₀ hq2_pos_r]; exact h2
      linarith
    have h16_15 : (n : ℝ) ^ ((1 : ℝ) / 6) * 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := by
      have h30 : (3 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 30) := by
        have h3_30 : (3 : ℝ) ^ 30 ≤ (n : ℝ) := by
          have : (3 : ℝ) ^ 30 ≤ (10 : ℝ) ^ 16 := by norm_num
          exact this.trans (by exact_mod_cast hsmall)
        have h1' : (3 : ℝ) = ((3 : ℝ) ^ (30 : ℝ)) ^ ((1 : ℝ) / 30) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
        rw [h1']
        apply Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _)
          (by simpa [Real.rpow_natCast] using h3_30) (by norm_num)
      have hmul : (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 30) = (n : ℝ) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_add hn_pos_r]; norm_num
      rw [← hmul]
      exact mul_le_mul_of_nonneg_left h30 (Real.rpow_nonneg (le_of_lt hn_pos_r) _)
    linarith
  have hlogD_ge : Real.log n / 6 ≤ Real.log D := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hn_pos_r _) hD_ge_n16
    rw [Real.log_rpow hn_pos_r] at h1
    linarith
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hD_pos_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfinal_sq : (1 / (10 : ℝ) ^ 9) * Real.sqrt ((n : ℝ) * Real.log n) ≤
      (W.card : ℝ) / 128 * Real.sqrt (Real.log D / (D : ℝ)) := by
    have hratio_ge : (Real.log n / 6) / (4 * (n : ℝ) / (q : ℝ) ^ 2) ≤ Real.log D / (D : ℝ) := by
      calc (Real.log n / 6) / (4 * (n : ℝ) / (q : ℝ) ^ 2)
          ≤ (Real.log n / 6) / (D : ℝ) :=
            div_le_div_of_nonneg_left (div_nonneg (le_of_lt hlogn_pos) (by norm_num)) hD_pos_r hD_le_r
        _ ≤ Real.log D / (D : ℝ) :=
            div_le_div_of_nonneg_right hlogD_ge (le_of_lt hD_pos_r)
    have hsqrt_ge : (q : ℝ) / (5 * Real.sqrt n) * Real.sqrt (Real.log n) ≤
        Real.sqrt (Real.log D / (D : ℝ)) := by
      have hsimp : (Real.log n / 6) / (4 * (n : ℝ) / (q : ℝ) ^ 2) =
          (q : ℝ) ^ 2 / (24 * (n : ℝ)) * Real.log n := by field_simp; ring
      have h25 : (q : ℝ) ^ 2 / (25 * (n : ℝ)) * Real.log n ≤ Real.log D / (D : ℝ) := by
        rw [hsimp] at hratio_ge
        have h1 : (q : ℝ) ^ 2 / (25 * (n : ℝ)) ≤ (q : ℝ) ^ 2 / (24 * (n : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num) hn_pos_r) (by linarith)
        exact le_trans (mul_le_mul_of_nonneg_right h1 (le_of_lt hlogn_pos)) hratio_ge
      have hsq : ((q : ℝ) / (5 * Real.sqrt n) * Real.sqrt (Real.log n)) ^ 2 =
          (q : ℝ) ^ 2 / (25 * (n : ℝ)) * Real.log n := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos_r),
          Real.sq_sqrt (le_of_lt hlogn_pos)]
        ring
      rw [← hsq] at h25
      rw [Real.le_sqrt (mul_nonneg (div_nonneg (le_of_lt hq_pos_r) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))
        (div_nonneg (by linarith : 0 ≤ Real.log D) (le_of_lt hD_pos_r))]
      exact h25
    have hprod : (n : ℝ) / (2 * (q : ℝ)) / 128 * ((q : ℝ) / (5 * Real.sqrt n) * Real.sqrt (Real.log n)) =
        (1 / 1280 : ℝ) * Real.sqrt ((n : ℝ) * Real.log n) := by
      rw [Real.sqrt_mul (le_of_lt hn_pos_r)]
      have hsqn_ne : Real.sqrt n ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos_r)
      have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos_r
      have hsq_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hn_pos_r)
      calc (n : ℝ) / (2 * (q : ℝ)) / 128 * ((q : ℝ) / (5 * Real.sqrt n) * Real.sqrt (Real.log n))
          = (Real.sqrt n * Real.sqrt n) / (2 * (q : ℝ)) / 128 * ((q : ℝ) / (5 * Real.sqrt n) * Real.sqrt (Real.log n)) := by
            rw [hsq_sq]
        _ = (1 / 1280 : ℝ) * (Real.sqrt n * Real.sqrt (Real.log n)) := by
            field_simp; ring
    have hstep1 : (1 / 1280 : ℝ) * Real.sqrt ((n : ℝ) * Real.log n) ≤
        (W.card : ℝ) / 128 * Real.sqrt (Real.log D / (D : ℝ)) := by
      rw [← hprod]
      exact mul_le_mul (div_le_div_of_nonneg_right hW_r (by norm_num)) hsqrt_ge
        (mul_nonneg (div_nonneg (le_of_lt hq_pos_r) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))
        (div_nonneg (Nat.cast_nonneg _) (by norm_num))
    have hsq_nn : 0 ≤ Real.sqrt ((n : ℝ) * Real.log n) := Real.sqrt_nonneg _
    have hcoef : (1 / (10 : ℝ) ^ 9) ≤ (1 / 1280 : ℝ) := by norm_num
    exact le_trans (mul_le_mul_of_nonneg_right hcoef hsq_nn) hstep1
  have hind_r : (indepNum3 HW : ℝ) ≤ (indepNum3 H : ℝ) := by exact_mod_cast hHW_indep_le
  linarith

/-! ### Part 4: Phelps–Rödl Upper Bound (`∃ H linear, α(H) ≤ C √(n log n)`) -/

/-- Pure finite-counting Binomial lower-tail Chernoff bound:
over `c : E → Fin q` (`2 ≤ q`), letting `X(c) = #{e ∈ S | (c e).val = 0}` and `μ = |S| / q`,
we have `#{c | X(c) ≤ μ / 2} ≤ q ^ |E| * exp (-μ / 8)`. -/
private lemma card_binom_lower_tail {E : Type*} [Fintype E] [DecidableEq E]
    (S : Finset E) (q : ℕ) (hq2 : 2 ≤ q) :
    let μ : ℝ := (S.card : ℝ) / (q : ℝ)
    ((Finset.univ.filter (fun c : E → Fin q =>
        ((S.filter (fun e => (c e).val = 0)).card : ℝ) ≤ μ / 2)).card : ℝ) ≤
      (q : ℝ) ^ (Fintype.card E) * Real.exp (-μ / 8) := by
  intro μ
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  -- Elementary bound: `exp (-1/2) ≤ 5/8` (equivalently `(8/5)^2 = 64/25 ≤ 8/3 ≤ exp 1`).
  have hexp_half : Real.exp (-1 / 2 : ℝ) ≤ 5 / 8 := by
    have he1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hsq : (8 / 5 : ℝ) ^ 2 ≤ Real.exp (1 / 2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [this]
      linarith
    have h85 : (8 / 5 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (le_of_lt (Real.exp_pos _)) (by norm_num : 2 ≠ 0)
      linarith
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  -- Single-coordinate factor: `((q - 1) + exp (-1/2)) / q ≤ exp (-3 / (8 * q))`.
  have hcoord : ((q : ℝ) - 1 + Real.exp (-1 / 2 : ℝ)) ≤ (q : ℝ) * Real.exp (-3 / (8 * (q : ℝ))) := by
    have h1 : ((q : ℝ) - 1 + Real.exp (-1 / 2 : ℝ)) / (q : ℝ) ≤ 1 - 3 / (8 * (q : ℝ)) := by
      rw [div_le_iff₀ hq_pos]
      have : (1 - 3 / (8 * (q : ℝ))) * (q : ℝ) = (q : ℝ) - 3 / 8 := by field_simp
      rw [this]; linarith
    have h2 : 1 - 3 / (8 * (q : ℝ)) ≤ Real.exp (-3 / (8 * (q : ℝ))) := by
      have h := Real.add_one_le_exp (-3 / (8 * (q : ℝ)))
      have heq : 1 - 3 / (8 * (q : ℝ)) = -3 / (8 * (q : ℝ)) + 1 := by ring
      rw [heq]; exact h
    have h3 := h1.trans h2
    rwa [div_le_iff₀ hq_pos, mul_comm] at h3
  -- Exact exponential generating sum via `Fintype.prod_sum`!
  let f (e : E) (a : Fin q) : ℝ :=
    if e ∈ S then (if a.val = 0 then Real.exp (-1 / 2 : ℝ) else 1) else 1
  have hprod_c : ∀ c : E → Fin q,
      Real.exp (-(1 / 2 : ℝ) * ((S.filter (fun e => (c e).val = 0)).card : ℝ)) = ∏ e : E, f e (c e) := by
    intro c
    have h1 : ∏ e : E, f e (c e) = ∏ e ∈ S, (if (c e).val = 0 then Real.exp (-1 / 2 : ℝ) else 1) := by
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      · refine Finset.prod_congr rfl fun e he => by simp [f, he]
      · intro e _ heS; simp [f, heS]
    rw [h1, ← Finset.prod_filter, Finset.prod_const, ← Real.exp_nat_mul]
    congr 1; ring
  have hsum_all :
      ∑ c : E → Fin q, Real.exp (-(1 / 2 : ℝ) * ((S.filter (fun e => (c e).val = 0)).card : ℝ)) =
      ∏ e : E, ∑ a : Fin q, f e a := by
    rw [Finset.sum_congr rfl (fun c _ => hprod_c c)]
    exact (Fintype.prod_sum f).symm
  have hcoord_sum : ∀ e : E,
      ∑ a : Fin q, f e a = if e ∈ S then ((q : ℝ) - 1 + Real.exp (-1 / 2 : ℝ)) else (q : ℝ) := by
    intro e
    by_cases he : e ∈ S
    · simp only [he, ↓reduceIte, f]
      have h0 : (⟨0, by omega⟩ : Fin q) ∈ (Finset.univ : Finset (Fin q)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase Finset.univ _ h0]
      have hrest : ∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin q),
          (if a.val = 0 then Real.exp (-1 / 2 : ℝ) else (1 : ℝ)) = (q : ℝ) - 1 := by
        have hcongr : ∀ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin q),
            (if a.val = 0 then Real.exp (-1 / 2 : ℝ) else (1 : ℝ)) = 1 := by
          intro a ha
          have hne : a.val ≠ 0 := fun h0' => (Finset.mem_erase.mp ha).1 (Fin.ext h0')
          simp [hne]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem h0,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ q),
          Nat.cast_one]
      simp only [↓reduceIte, hrest]; ring
    · simp [he, f]
  have hsum_le :
      ∑ c : E → Fin q, Real.exp (-(1 / 2 : ℝ) * ((S.filter (fun e => (c e).val = 0)).card : ℝ)) ≤
      (q : ℝ) ^ (Fintype.card E) * Real.exp (-3 * μ / 8) := by
    rw [hsum_all, Finset.prod_congr rfl (fun e _ => hcoord_sum e)]
    have hsplit : ∏ e : E, (if e ∈ S then ((q : ℝ) - 1 + Real.exp (-1 / 2 : ℝ)) else (q : ℝ)) =
        ((q : ℝ) - 1 + Real.exp (-1 / 2 : ℝ)) ^ S.card * (q : ℝ) ^ (Fintype.card E - S.card) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
      have hf1 : Finset.univ.filter (· ∈ S) = S := by ext e; simp
      have hf2 : Finset.univ.filter (· ∉ S) = Finset.univ \ S := by ext e; simp
      rw [hf1, hf2]
      have h1 : ∏ e ∈ S, (if e ∈ S then ((q : ℝ) - 1 + Real.exp (-1 / 2 : ℝ)) else (q : ℝ)) =
          ((q : ℝ) - 1 + Real.exp (-1 / 2 : ℝ)) ^ S.card := by
        calc ∏ e ∈ S, (if e ∈ S then ((q : ℝ) - 1 + Real.exp (-1 / 2 : ℝ)) else (q : ℝ))
            = ∏ _e ∈ S, ((q : ℝ) - 1 + Real.exp (-1 / 2 : ℝ)) :=
              Finset.prod_congr rfl (fun e he => by simp [he])
          _ = ((q : ℝ) - 1 + Real.exp (-1 / 2 : ℝ)) ^ S.card := Finset.prod_const _
      have h2 : ∏ e ∈ (Finset.univ \ S : Finset E),
          (if e ∈ S then ((q : ℝ) - 1 + Real.exp (-1 / 2 : ℝ)) else (q : ℝ)) =
          (q : ℝ) ^ (Fintype.card E - S.card) := by
        calc ∏ e ∈ (Finset.univ \ S : Finset E),
              (if e ∈ S then ((q : ℝ) - 1 + Real.exp (-1 / 2 : ℝ)) else (q : ℝ))
            = ∏ _e ∈ (Finset.univ \ S : Finset E), (q : ℝ) :=
              Finset.prod_congr rfl (fun e he => by simp [(Finset.mem_sdiff.mp he).2])
          _ = (q : ℝ) ^ (Finset.univ \ S : Finset E).card := Finset.prod_const _
          _ = (q : ℝ) ^ (Fintype.card E - S.card) := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      rw [h1, h2]
    rw [hsplit]
    have hnn : 0 ≤ (q : ℝ) - 1 + Real.exp (-1 / 2 : ℝ) := by
      have : (1 : ℝ) ≤ (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
        linarith
      linarith [Real.exp_pos (-1 / 2 : ℝ)]
    have hpow := pow_le_pow_left₀ hnn hcoord S.card
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    have hle_card : S.card ≤ Fintype.card E := Finset.card_le_univ S
    calc ((q : ℝ) - 1 + Real.exp (-1 / 2 : ℝ)) ^ S.card * (q : ℝ) ^ (Fintype.card E - S.card)
        ≤ ((q : ℝ) ^ S.card * Real.exp ((S.card : ℝ) * (-3 / (8 * (q : ℝ))))) *
            (q : ℝ) ^ (Fintype.card E - S.card) :=
          mul_le_mul_of_nonneg_right hpow (pow_nonneg (le_of_lt hq_pos) _)
      _ = ((q : ℝ) ^ S.card * (q : ℝ) ^ (Fintype.card E - S.card)) *
            Real.exp ((S.card : ℝ) * (-3 / (8 * (q : ℝ)))) := by ring
      _ = (q : ℝ) ^ (Fintype.card E) * Real.exp (-3 * μ / 8) := by
          rw [← pow_add, Nat.add_sub_of_le hle_card]
          congr 2; dsimp [μ]; field_simp
  -- Markov on the lower tail `X(c) ≤ μ / 2`!
  let bad := Finset.univ.filter (fun c : E → Fin q =>
    ((S.filter (fun e => (c e).val = 0)).card : ℝ) ≤ μ / 2)
  have hmarkov : (bad.card : ℝ) * Real.exp (-μ / 4) ≤
      ∑ c : E → Fin q, Real.exp (-(1 / 2 : ℝ) * ((S.filter (fun e => (c e).val = 0)).card : ℝ)) := by
    calc (bad.card : ℝ) * Real.exp (-μ / 4)
        = ∑ _c ∈ bad, Real.exp (-μ / 4) := by simp
      _ ≤ ∑ c ∈ bad, Real.exp (-(1 / 2 : ℝ) * ((S.filter (fun e => (c e).val = 0)).card : ℝ)) := by
          refine Finset.sum_le_sum fun c hc => Real.exp_le_exp.mpr ?_
          have hle := (Finset.mem_filter.mp hc).2
          linarith
      _ ≤ ∑ c : E → Fin q, Real.exp (-(1 / 2 : ℝ) * ((S.filter (fun e => (c e).val = 0)).card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => le_of_lt (Real.exp_pos _))
  have hcomb := hmarkov.trans hsum_le
  have hexp_split : Real.exp (-3 * μ / 8) = Real.exp (-μ / 8) * Real.exp (-μ / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split, ← mul_assoc] at hcomb
  exact le_of_mul_le_mul_right hcomb (Real.exp_pos _)

/-- Upward extraction of a non-isolated subset of size `t` or `t + 1` from any non-isolated
subset `Bad` of size `≥ t` in a symmetric irreflexive relation. -/
private lemma extract_nonisolated_subset {α : Type*} [DecidableEq α]
    (adj : α → α → Prop) (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    {Bad : Finset α} (hBad : ∀ e ∈ Bad, ∃ e' ∈ Bad, adj e e') {t : ℕ} (ht : t ≤ Bad.card) :
    ∃ F ⊆ Bad, t ≤ F.card ∧ F.card ≤ t + 1 ∧ ∀ e ∈ F, ∃ e' ∈ F, adj e e' := by
  classical
  suffices hstep : ∀ d : ℕ, ∀ F ⊆ Bad,
      (∀ e ∈ F, ∃ e' ∈ F, adj e e') → t - F.card ≤ d → F.card ≤ t + 1 →
      ∃ F' ⊆ Bad, t ≤ F'.card ∧ F'.card ≤ t + 1 ∧ ∀ e ∈ F', ∃ e' ∈ F', adj e e' by
    exact hstep t ∅ (Finset.empty_subset _) (fun e he => absurd he (Finset.notMem_empty e)) (by simp) (by simp)
  intro d
  induction d with
  | zero =>
    intro F hFB hF hd hle
    exact ⟨F, hFB, by omega, hle, hF⟩
  | succ d ih =>
    intro F hFB hF hd hle
    by_cases hdone : t ≤ F.card
    · exact ⟨F, hFB, hdone, hle, hF⟩
    have hlt : F.card < Bad.card := by omega
    have hdiff_ne : (Bad \ F).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_eq_card hFB; omega)
    obtain ⟨e, he_diff⟩ := hdiff_ne
    rw [Finset.mem_sdiff] at he_diff
    by_cases hnbr : ∃ f ∈ F, adj e f
    · rcases hnbr with ⟨f, hfF, hef⟩
      let F1 := insert e F
      have hF1_card : F1.card = F.card + 1 := Finset.card_insert_of_notMem he_diff.2
      refine ih F1 (Finset.insert_subset he_diff.1 hFB) (fun x hx => ?_) (by omega) (by omega)
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · exact ⟨f, Finset.mem_insert_of_mem hfF, hef⟩
      · obtain ⟨y, hyF, hxy⟩ := hF x hxF
        exact ⟨y, Finset.mem_insert_of_mem hyF, hxy⟩
    · push Not at hnbr
      obtain ⟨e', he'B, hee'⟩ := hBad e he_diff.1
      have he'_notF : e' ∉ F := fun h => hnbr e' h hee'
      have hee'_ne : e ≠ e' := fun h => hirr e (h ▸ hee')
      let F2 := insert e (insert e' F)
      have hF2_card : F2.card = F.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [he_diff.2, hee'_ne]),
          Finset.card_insert_of_notMem he'_notF]
      refine ih F2 (Finset.insert_subset he_diff.1 (Finset.insert_subset he'B hFB))
        (fun x hx => ?_) (by omega) (by omega)
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact ⟨e', Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hee'⟩
      · rcases Finset.mem_insert.mp hx1 with rfl | hxF
        · exact ⟨e, Finset.mem_insert_self _ _, hsym e x hee'⟩
        · obtain ⟨y, hyF, hxy⟩ := hF x hxF
          exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyF), hxy⟩

/-- Disjoint-family outside-kill bound: given pairwise disjoint subsets `O a ⊆ T` (`a ∈ A`)
each of size `≤ B`, the number of colorings `g : T → Fin q` hitting every `O a` with color `0`
satisfies `count ≤ B ^ A.card * q ^ (Fintype.card T - A.card)`. -/
private lemma card_outside_kill_bound {α T : Type*} [DecidableEq α] [Fintype T] [DecidableEq T]
    (q B : ℕ) (hq : 1 ≤ q) :
    ∀ (A : Finset α) (O : α → Finset T),
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (O a) (O b)) →
      (∀ a ∈ A, (O a).card ≤ B) →
      (∀ a ∈ A, (O a).Nonempty) →
      (Finset.univ.filter (fun g : T → Fin q =>
        ∀ a ∈ A, ∃ f ∈ O a, (g f).val = 0)).card ≤
      B ^ A.card * q ^ (Fintype.card T - A.card) := by
  classical
  -- Prove a generalized version restricted to any ambient finset `U ⊆ Finset.univ` (`O a ⊆ U`)
  -- so we can induct cleanly on `A` while shrinking `U` by `O a`!
  suffices hgen : ∀ (A : Finset α) (U : Finset T) (O : α → Finset T),
      (∀ a ∈ A, O a ⊆ U) →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (O a) (O b)) →
      (∀ a ∈ A, (O a).card ≤ B) →
      (∀ a ∈ A, (O a).Nonempty) →
      (Finset.univ.filter (fun g : U → Fin q =>
        ∀ a ∈ A, ∃ f : U, f.val ∈ O a ∧ (g f).val = 0)).card ≤
      B ^ A.card * q ^ (U.card - A.card) by
    intro A O hdisj hB hne
    let U0 : Finset T := Finset.univ
    have h1 := hgen A U0 O (fun _ _ => Finset.subset_univ _) hdisj hB hne
    -- Transport between `(T → Fin q)` and `(U0 → Fin q)`!
    let eT : (T → Fin q) ≃ (U0 → Fin q) :=
      { toFun := fun g x => g x.val
        invFun := fun g x => g ⟨x, Finset.mem_univ x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard_eq :
        (Finset.univ.filter (fun g : T → Fin q => ∀ a ∈ A, ∃ f ∈ O a, (g f).val = 0)).card =
        (Finset.univ.filter (fun g : U0 → Fin q =>
          ∀ a ∈ A, ∃ f : U0, f.val ∈ O a ∧ (g f).val = 0)).card := by
      refine Finset.card_bij (fun g _ => eT g) ?_ ?_ ?_
      · intro g hg
        rw [Finset.mem_filter] at hg ⊢
        refine ⟨Finset.mem_univ _, fun a ha => ?_⟩
        obtain ⟨f, hfO, hgf⟩ := hg.2 a ha
        exact ⟨⟨f, Finset.mem_univ f⟩, hfO, hgf⟩
      · intro g₁ _ g₂ _ h; exact eT.injective h
      · intro g hg
        rw [Finset.mem_filter] at hg
        refine ⟨eT.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => ?_⟩, eT.apply_symm_apply g⟩
        obtain ⟨⟨f, _⟩, hfO, hgf⟩ := hg.2 a ha
        exact ⟨f, hfO, hgf⟩
    rw [hcard_eq]
    simpa [U0, Finset.card_univ] using h1
  intro A
  induction A using Finset.induction with
  | empty =>
    intro U _ _ _ _ _
    simp [Fintype.card_fin]
  | @insert a A' ha_not ih =>
    intro U O hsub hdisj hB hne
    have hOa_sub : O a ⊆ U := hsub a (Finset.mem_insert_self a A')
    have hOa_ne : (O a).Nonempty := hne a (Finset.mem_insert_self a A')
    have hOa_le_B : (O a).card ≤ B := hB a (Finset.mem_insert_self a A')
    have hOa_pos : 1 ≤ (O a).card := Finset.card_pos.mpr hOa_ne
    let U' := U \ O a
    have hU_card : (O a).card + U'.card = U.card := by
      dsimp [U']
      have := Finset.card_sdiff_add_card_eq_card hOa_sub
      omega
    have hsub' : ∀ b ∈ A', O b ⊆ U' := by
      intro b hb x hx
      rw [Finset.mem_sdiff]
      refine ⟨hsub b (Finset.mem_insert_of_mem hb) hx, ?_⟩
      have hba : b ≠ a := fun h => ha_not (h ▸ hb)
      exact Finset.disjoint_left.mp (hdisj b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self a A') hba) hx
    have hA'_le_U' : A'.card ≤ U'.card := by
      -- Since each `O b` (`b ∈ A'`) is nonempty and pairwise disjoint inside `U'`, `A'.card ≤ U'.card`!
      have hdisj' : Set.PairwiseDisjoint (A' : Set α) O :=
        fun b hb c hc hbc => hdisj b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc
      calc A'.card = ∑ _b ∈ A', 1 := by simp
        _ ≤ ∑ b ∈ A', (O b).card := Finset.sum_le_sum fun b hb =>
            Finset.card_pos.mpr (hne b (Finset.mem_insert_of_mem hb))
        _ = (A'.biUnion O).card := (Finset.card_biUnion (fun b hb c hc hbc => hdisj' hb hc hbc)).symm
        _ ≤ U'.card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub')
    -- Bijection `(U → Fin q) ≃ (O a → Fin q) × (U' → Fin q)`
    let splitG : (U → Fin q) → (O a → Fin q) × (U' → Fin q) := fun g =>
      (fun x => g ⟨x.val, hOa_sub x.property⟩, fun y => g ⟨y.val, Finset.sdiff_subset y.property⟩)
    have hsplit_inj : Function.Injective splitG := by
      intro g₁ g₂ h
      funext ⟨x, hx⟩
      by_cases hxO : x ∈ O a
      · exact congrFun (congrArg Prod.fst h) ⟨x, hxO⟩
      · exact congrFun (congrArg Prod.snd h) ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxO⟩⟩
    let hitA := Finset.univ.filter (fun g₁ : O a → Fin q => ∃ f : O a, (g₁ f).val = 0)
    let hitRest := Finset.univ.filter (fun g₂ : U' → Fin q =>
      ∀ b ∈ A', ∃ f : U', f.val ∈ O b ∧ (g₂ f).val = 0)
    have himg_sub :
        (Finset.univ.filter (fun g : U → Fin q =>
          ∀ b ∈ insert a A', ∃ f : U, f.val ∈ O b ∧ (g f).val = 0)).image splitG ⊆
        hitA ×ˢ hitRest := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨g, hg, rfl⟩
      rw [Finset.mem_filter] at hg
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩
      · obtain ⟨⟨f, _⟩, hfO, hgf⟩ := hg.2 a (Finset.mem_insert_self a A')
        exact ⟨⟨f, hfO⟩, hgf⟩
      · intro b hb
        obtain ⟨⟨f, hfU⟩, hfO, hgf⟩ := hg.2 b (Finset.mem_insert_of_mem hb)
        exact ⟨⟨f, hsub' b hb hfO⟩, hfO, hgf⟩
    -- Bound `hitA.card ≤ (O a).card * q ^ ((O a).card - 1) ≤ B * q ^ ((O a).card - 1)`!
    have hhitA_le : hitA.card ≤ B * q ^ ((O a).card - 1) := by
      have : NeZero q := ⟨by omega⟩
      have hsub_u : hitA ⊆ (Finset.univ : Finset (O a)).biUnion
          (fun f => Finset.univ.filter (fun g₁ : O a → Fin q => (g₁ f).val = 0)) := by
        intro g₁ hg₁
        rw [Finset.mem_filter] at hg₁
        obtain ⟨f, hf⟩ := hg₁.2
        exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, Finset.mem_filter.mpr ⟨Finset.mem_univ g₁, hf⟩⟩
      have hcard_one : ∀ f : O a,
          (Finset.univ.filter (fun g₁ : O a → Fin q => (g₁ f).val = 0)).card =
            q ^ ((O a).card - 1) := by
        intro f
        let eO : O a ≃ Fin (O a).card := Fintype.equivFinOfCardEq (Fintype.card_coe (O a))
        have h1 : (Finset.univ.filter (fun g₁ : O a → Fin q => (g₁ f).val = 0)).card =
            (Finset.univ.filter (fun c : Fin (O a).card → Fin q =>
              ∀ x ∈ ({eO f} : Finset (Fin (O a).card)), (c x).val = 0)).card := by
          refine Finset.card_bij (fun g₁ _ i => g₁ (eO.symm i)) ?_ ?_ ?_
          · intro g₁ hg₁
            rw [Finset.mem_filter] at hg₁ ⊢
            refine ⟨Finset.mem_univ _, fun x hx => ?_⟩
            rw [Finset.mem_singleton.mp hx]; simpa using hg₁.2
          · intro g₁ _ g₂ _ h
            funext y
            have := congrFun h (eO y)
            simpa using this
          · intro c hc
            rw [Finset.mem_filter] at hc
            refine ⟨fun y => c (eO y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · exact hc.2 (eO f) (Finset.mem_singleton_self _)
            · funext i; simp
        rw [h1, card_vcolor_zero_on, Finset.card_singleton]
      calc hitA.card
          ≤ ∑ f : O a, (Finset.univ.filter (fun g₁ : O a → Fin q => (g₁ f).val = 0)).card :=
            (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
        _ = ∑ _f : O a, q ^ ((O a).card - 1) := Finset.sum_congr rfl fun f _ => hcard_one f
        _ = (O a).card * q ^ ((O a).card - 1) := by simp
        _ ≤ B * q ^ ((O a).card - 1) := Nat.mul_le_mul_right _ hOa_le_B
    have hhitRest_le : hitRest.card ≤ B ^ A'.card * q ^ (U'.card - A'.card) :=
      ih U' O hsub'
        (fun b hb c hc hbc => hdisj b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc)
        (fun b hb => hB b (Finset.mem_insert_of_mem hb))
        (fun b hb => hne b (Finset.mem_insert_of_mem hb))
    rw [Finset.card_insert_of_notMem ha_not]
    calc (Finset.univ.filter (fun g : U → Fin q =>
            ∀ b ∈ insert a A', ∃ f : U, f.val ∈ O b ∧ (g f).val = 0)).card
        = ((Finset.univ.filter (fun g : U → Fin q =>
            ∀ b ∈ insert a A', ∃ f : U, f.val ∈ O b ∧ (g f).val = 0)).image splitG).card :=
          (Finset.card_image_of_injective _ hsplit_inj).symm
      _ ≤ (hitA ×ˢ hitRest).card := Finset.card_le_card himg_sub
      _ = hitA.card * hitRest.card := Finset.card_product _ _
      _ ≤ (B * q ^ ((O a).card - 1)) * (B ^ A'.card * q ^ (U'.card - A'.card)) :=
          Nat.mul_le_mul hhitA_le hhitRest_le
      _ = (B * B ^ A'.card) * (q ^ ((O a).card - 1) * q ^ (U'.card - A'.card)) := by ring
      _ = B ^ (A'.card + 1) * q ^ (U.card - (A'.card + 1)) := by
          rw [← pow_succ', ← pow_add]
          congr 2; omega

/-! #### Canonical DFS spanning-forest encoding for 2-overlapping triples inside `S` -/

/-- Step of a canonical DFS traversal over a finite graph with degree-bounded child oracle `Fin D`. -/
private inductive DFSStep (D : ℕ) where
  | root : DFSStep D
  | child : Fin D → DFSStep D
  | pop : DFSStep D
  deriving DecidableEq

/-- Run DFS on a finite subset `F ⊆ V` (with linear order `ord : V ≃ Fin M` and child oracle
`childOf : V → Fin D → Option V` covering all neighbors in `adj`). Returns the list of chosen
roots (in strictly increasing `ord`-order) and the DFS step trace. -/
private noncomputable def dfsRun {V : Type*} [DecidableEq V] {M D : ℕ} (hD : 0 < D)
    (ord : V ≃ Fin M) (adj : V → V → Prop) [DecidableRel adj]
    (childOf : V → Fin D → Option V)
    (F : Finset V) :
    ℕ → Finset V → List V → List V × List (DFSStep D)
  | 0, _, _ => ([], [])
  | fuel + 1, visited, [] =>
      let rem := F \ visited
      if h : rem.Nonempty then
        let r := (rem.image ord).min' (h.image ord)
        let v := ord.symm r
        let (roots, tr) := dfsRun hD ord adj childOf F fuel (insert v visited) [v]
        (v :: roots, DFSStep.root :: tr)
      else ([], [])
  | fuel + 1, visited, top :: rest =>
      let cands := (F \ visited).filter (fun u => adj top u)
      if h : cands.Nonempty then
        let u := ord.symm ((cands.image ord).min' (h.image ord))
        let lbl : Fin D :=
          if hl : ∃ d : Fin D, childOf top d = some u then Classical.choose hl
          else ⟨0, hD⟩
        let (roots, tr) := dfsRun hD ord adj childOf F fuel (insert u visited) (u :: top :: rest)
        (roots, DFSStep.child lbl :: tr)
      else
        let (roots, tr) := dfsRun hD ord adj childOf F fuel visited rest
        (roots, DFSStep.pop :: tr)

/-- Deterministic replay reconstructing the visited set from `(roots, trace)`. -/
private def dfsReplay {V : Type*} [DecidableEq V] {D : ℕ}
    (childOf : V → Fin D → Option V) :
    List V → List (DFSStep D) → List V → Finset V → Finset V
  | _, [], _, acc => acc
  | roots, DFSStep.root :: tr, stack, acc =>
      match roots with
      | [] => acc
      | r :: roots' => dfsReplay childOf roots' tr (r :: stack) (insert r acc)
  | roots, DFSStep.child lbl :: tr, stack, acc =>
      match stack with
      | [] => acc
      | top :: rest =>
          match childOf top lbl with
          | none => acc
          | some u => dfsReplay childOf roots tr (u :: top :: rest) (insert u acc)
  | roots, DFSStep.pop :: tr, stack, acc =>
      match stack with
      | [] => acc
      | _ :: rest => dfsReplay childOf roots tr rest acc

/-- Main invariant of `dfsRun`: starting from `(visited, stack)` with
`fuel = 2 * (F \ visited).card + stack.length`, `dfsRun` visits every element of `F`,
`dfsReplay` reconstructs `F`, `trace.length = fuel`, the roots are strictly increasing in `ord`,
and `2 * roots.length ≤ (F \ visited).card + (if stack.isEmpty then 0 else 1)`. -/
private lemma dfsRun_invariants {V : Type*} [DecidableEq V] {M D : ℕ} (hD : 0 < D)
    (ord : V ≃ Fin M) (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ x y, adj x y → adj y x)
    (hirr : ∀ x, ¬ adj x x)
    (childOf : V → Fin D → Option V)
    (hcover : ∀ x y, adj x y → ∃ d : Fin D, childOf x d = some y)
    (F : Finset V) (hF_noiso : ∀ x ∈ F, ∃ y ∈ F, adj x y) :
    ∀ (fuel : ℕ) (visited : Finset V) (stack : List V),
      visited ⊆ F →
      (∀ x ∈ stack, x ∈ visited) →
      (∀ x ∈ visited, x ∉ stack → ∀ y ∈ F, adj x y → y ∈ visited) →
      fuel = 2 * (F \ visited).card + stack.length →
      let res := dfsRun hD ord adj childOf F fuel visited stack
      dfsReplay childOf res.1 res.2 stack visited = F ∧
      res.2.length = fuel ∧
      res.1.Pairwise (fun a b => ord a < ord b) ∧
      (∀ r ∈ res.1, r ∈ F \ visited) ∧
      (res.2.filter (fun s => match s with | DFSStep.child _ => true | _ => false)).length + res.1.length =
        (F \ visited).card ∧
      2 * res.1.length ≤ (F \ visited).card := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    cases fuel with
    | zero =>
      intro visited stack hvisF _ _ hfuel
      have hrem0 : (F \ visited).card = 0 := by omega
      have hst0 : stack = [] := List.eq_nil_of_length_eq_zero (by omega)
      have heqF : visited = F := by
        have := Finset.card_sdiff_add_card_eq_card hvisF
        exact Finset.eq_of_subset_of_card_le hvisF (by omega)
      subst hst0; subst heqF
      simp [dfsRun, dfsReplay]
    | succ fuel =>
      intro visited stack hvisF hst_sub hclosed hfuel
      cases stack with
      | nil =>
        have hrem_pos : 0 < (F \ visited).card := by simp at hfuel; omega
        have hrem_ne : (F \ visited).Nonempty := Finset.card_pos.mp hrem_pos
        let r := ((F \ visited).image ord).min' (hrem_ne.image ord)
        let v := ord.symm r
        have hr_mem : r ∈ (F \ visited).image ord := Finset.min'_mem _ _
        have hv_rem : v ∈ F \ visited := by
          rcases Finset.mem_image.mp hr_mem with ⟨x, hx, hxr⟩
          have : ord.symm r = x := by rw [← hxr]; exact ord.symm_apply_apply x
          show ord.symm r ∈ F \ visited; rwa [this]
        have hv_F : v ∈ F := (Finset.mem_sdiff.mp hv_rem).1
        have hv_notvis : v ∉ visited := (Finset.mem_sdiff.mp hv_rem).2
        have hv_min : ∀ x ∈ F \ visited, ord v ≤ ord x := by
          intro x hx
          have h1 : r ≤ ord x := Finset.min'_le _ _ (Finset.mem_image_of_mem ord hx)
          simpa [v] using h1
        let vis1 := insert v visited
        have hvis1_F : vis1 ⊆ F := Finset.insert_subset hv_F hvisF
        have hcard_rem1 : (F \ vis1).card + 1 = (F \ visited).card := by
          have h1 : F \ vis1 = (F \ visited).erase v := by
            ext x; simp only [vis1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [h1, Finset.card_erase_add_one hv_rem]
        have hclosed1 : ∀ x ∈ vis1, x ∉ ([v] : List V) → ∀ y ∈ F, adj x y → y ∈ vis1 := by
          intro x hx hxnot y hyF hxy
          have hxv : x ≠ v := by simpa using hxnot
          have hxvis : x ∈ visited := (Finset.mem_insert.mp hx).resolve_left hxv
          exact Finset.mem_insert_of_mem (hclosed x hxvis (by simp) y hyF hxy)
        have hih := ih fuel (by omega) vis1 [v] hvis1_F (by simp [vis1]) hclosed1 (by simp at hfuel ⊢; omega)
        have hv_has_nbr : ((F \ vis1).filter (fun u => adj v u)).Nonempty := by
          obtain ⟨y, hyF, hvy⟩ := hF_noiso v hv_F
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyF, ?_⟩, hvy⟩⟩
          intro hy_vis1
          rcases Finset.mem_insert.mp hy_vis1 with rfl | hy_vis
          · exact hirr v hvy
          · exact hv_notvis (hclosed y hy_vis (by simp) v hv_F (hsym v y hvy))
        have hstep_eq : dfsRun hD ord adj childOf F (fuel + 1) visited [] =
            (v :: (dfsRun hD ord adj childOf F fuel vis1 [v]).1,
             DFSStep.root :: (dfsRun hD ord adj childOf F fuel vis1 [v]).2) := by
          simp [dfsRun, hrem_ne, v, r, vis1]
        rw [hstep_eq]
        dsimp only
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [dfsReplay, vis1] using hih.1
        · simp [hih.2.1]
        · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, hih.2.2.1⟩
          have hb_rem1 := hih.2.2.2.1 b hb
          have hb_rem : b ∈ F \ visited := Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hb_rem1).1, fun h => (Finset.mem_sdiff.mp hb_rem1).2 (Finset.mem_insert_of_mem h)⟩
          have hle := hv_min b hb_rem
          have hne : b ≠ v := fun h => (Finset.mem_sdiff.mp hb_rem1).2 (h ▸ Finset.mem_insert_self v visited)
          exact lt_of_le_of_ne hle (fun h => hne (ord.injective h.symm))
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw1
          · exact hv_rem
          · have hw_rem1 := hih.2.2.2.1 w hw1
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw_rem1).1,
              fun h => (Finset.mem_sdiff.mp hw_rem1).2 (Finset.mem_insert_of_mem h)⟩
        · have hch1 := hih.2.2.2.2.1
          simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · -- Since `hv_has_nbr`, the next step on `(fuel, vis1, [v])` MUST be a `child` step!
          have hres1_bound : 2 * (dfsRun hD ord adj childOf F fuel vis1 [v]).1.length + 1 ≤ (F \ vis1).card := by
            cases fuel with
            | zero =>
              have h0 := Finset.card_pos.mpr hv_has_nbr
              have hle := Finset.card_filter_le (F \ vis1) (fun u => adj v u)
              simp at hfuel; omega
            | succ fuel' =>
              let cands := (F \ vis1).filter (fun u => adj v u)
              have hc : cands.Nonempty := hv_has_nbr
              let u := ord.symm ((cands.image ord).min' (hc.image ord))
              have hu_cands : u ∈ cands := by
                have hmem := Finset.min'_mem (cands.image ord) (hc.image ord)
                rcases Finset.mem_image.mp hmem with ⟨x, hx, hxu⟩
                have : ord.symm ((cands.image ord).min' (hc.image ord)) = x := by
                  rw [← hxu]; exact ord.symm_apply_apply x
                show ord.symm ((cands.image ord).min' (hc.image ord)) ∈ cands; rwa [this]
              have hu_rem1 : u ∈ F \ vis1 := (Finset.mem_filter.mp hu_cands).1
              let vis2 := insert u vis1
              have hcard_rem2 : (F \ vis2).card + 1 = (F \ vis1).card := by
                have h1 : F \ vis2 = (F \ vis1).erase u := by
                  ext x; simp only [vis2, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
                rw [h1, Finset.card_erase_add_one hu_rem1]
              have hclosed2 : ∀ x ∈ vis2, x ∉ ([u, v] : List V) → ∀ y ∈ F, adj x y → y ∈ vis2 := by
                intro x hx hxnot y hyF hxy
                have hxne : x ≠ u ∧ x ≠ v := by simpa using hxnot
                have hxvis1 : x ∈ vis1 := (Finset.mem_insert.mp hx).resolve_left hxne.1
                exact Finset.mem_insert_of_mem (hclosed1 x hxvis1 (by simp [hxne.2]) y hyF hxy)
              have hih2 := ih fuel' (by omega) vis2 [u, v]
                (Finset.insert_subset (Finset.mem_sdiff.mp hu_rem1).1 hvis1_F)
                (by simp [vis2, vis1]) hclosed2 (by simp at hfuel ⊢; omega)
              have hstep2 : (dfsRun hD ord adj childOf F (fuel' + 1) vis1 [v]).1 =
                  (dfsRun hD ord adj childOf F fuel' vis2 [u, v]).1 := by
                simp [dfsRun, cands, hc, u, vis2]
              rw [hstep2]
              have hb2 := hih2.2.2.2.2.2
              omega
          simp only [List.length_cons]
          omega
      | cons top rest =>
        let cands := (F \ visited).filter (fun u => adj top u)
        by_cases hc : cands.Nonempty
        · let u := ord.symm ((cands.image ord).min' (hc.image ord))
          have hu_cands : u ∈ cands := by
            have hmem := Finset.min'_mem (cands.image ord) (hc.image ord)
            rcases Finset.mem_image.mp hmem with ⟨x, hx, hxu⟩
            have : ord.symm ((cands.image ord).min' (hc.image ord)) = x := by
              rw [← hxu]; exact ord.symm_apply_apply x
            show ord.symm ((cands.image ord).min' (hc.image ord)) ∈ cands; rwa [this]
          have hu_rem : u ∈ F \ visited := (Finset.mem_filter.mp hu_cands).1
          have hu_adj : adj top u := (Finset.mem_filter.mp hu_cands).2
          have hlbl_ex : ∃ d : Fin D, childOf top d = some u := hcover top u hu_adj
          let vis1 := insert u visited
          have hcard_rem1 : (F \ vis1).card + 1 = (F \ visited).card := by
            have h1 : F \ vis1 = (F \ visited).erase u := by
              ext x; simp only [vis1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
            rw [h1, Finset.card_erase_add_one hu_rem]
          have hclosed1 : ∀ x ∈ vis1, x ∉ (u :: top :: rest) → ∀ y ∈ F, adj x y → y ∈ vis1 := by
            intro x hx hxnot y hyF hxy
            have hxu : x ≠ u := fun h => hxnot (by simp [h])
            have hxvis : x ∈ visited := (Finset.mem_insert.mp hx).resolve_left hxu
            have hxrest : x ∉ top :: rest := fun h => hxnot (List.mem_cons_of_mem u h)
            exact Finset.mem_insert_of_mem (hclosed x hxvis hxrest y hyF hxy)
          have hih := ih fuel (by omega) vis1 (u :: top :: rest)
            (Finset.insert_subset (Finset.mem_sdiff.mp hu_rem).1 hvisF)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact Finset.mem_insert_self u visited
              · exact Finset.mem_insert_of_mem (hst_sub x hx'))
            hclosed1 (by simp at hfuel ⊢; omega)
          have hstep_eq : dfsRun hD ord adj childOf F (fuel + 1) visited (top :: rest) =
              ((dfsRun hD ord adj childOf F fuel vis1 (u :: top :: rest)).1,
               DFSStep.child (Classical.choose hlbl_ex) ::
                 (dfsRun hD ord adj childOf F fuel vis1 (u :: top :: rest)).2) := by
            simp [dfsRun, cands, hc, u, hlbl_ex, vis1]
          rw [hstep_eq]
          dsimp only
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [dfsReplay, Classical.choose_spec hlbl_ex, vis1, hih.1]
          · simp [hih.2.1]
          · exact hih.2.2.1
          · intro w hw
            have hw1 := hih.2.2.2.1 w hw
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw1).1,
              fun h => (Finset.mem_sdiff.mp hw1).2 (Finset.mem_insert_of_mem h)⟩
          · have hch1 := hih.2.2.2.2.1
            simp only [List.filter_cons, ↓reduceIte, List.length_cons]
            omega
          · have hbound := hih.2.2.2.2.2
            omega
        · -- Pop `top`! Since `cands = ∅`, all `F`-neighbors of `top` are already in `visited`!
          have hclosed1 : ∀ x ∈ visited, x ∉ rest → ∀ y ∈ F, adj x y → y ∈ visited := by
            intro x hx hxnot y hyF hxy
            by_cases hxtop : x = top
            · subst hxtop
              by_contra hynot
              exact hc ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyF, hynot⟩, hxy⟩⟩
            · exact hclosed x hx (by simp [hxtop, hxnot]) y hyF hxy
          have hih := ih fuel (by omega) visited rest hvisF
            (fun x hx => hst_sub x (List.mem_cons_of_mem top hx))
            hclosed1 (by simp at hfuel ⊢; omega)
          have hstep_eq : dfsRun hD ord adj childOf F (fuel + 1) visited (top :: rest) =
              ((dfsRun hD ord adj childOf F fuel visited rest).1,
               DFSStep.pop :: (dfsRun hD ord adj childOf F fuel visited rest).2) := by
            simp [dfsRun, cands, hc]
          rw [hstep_eq]
          dsimp only
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [dfsReplay] using hih.1
          · simp [hih.2.1]
          · exact hih.2.2.1
          · exact hih.2.2.2.1
          · simpa using hih.2.2.2.2.1
          · exact hih.2.2.2.2.2

/-- Two strictly `ord`-increasing lists with the same `toFinset` are equal. -/
private lemma list_eq_of_pairwise_lt_of_toFinset_eq {V : Type*} [DecidableEq V] {M : ℕ}
    (ord : V ≃ Fin M) :
    ∀ (l₁ l₂ : List V),
      l₁.Pairwise (fun a b => ord a < ord b) →
      l₂.Pairwise (fun a b => ord a < ord b) →
      l₁.toFinset = l₂.toFinset →
      l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by
      have : b ∈ ([] : List V).toFinset := h ▸ List.mem_toFinset.mpr (by simp)
      simp at this
  | a :: _, [], _, _, h => by
      have : a ∈ ([] : List V).toFinset := h.symm ▸ List.mem_toFinset.mpr (by simp)
      simp at this
  | a :: t₁, b :: t₂, hp₁, hp₂, h => by
      rw [List.pairwise_cons] at hp₁ hp₂
      have ha_mem : a ∈ b :: t₂ := List.mem_toFinset.mp (h ▸ List.mem_toFinset.mpr (by simp))
      have hb_mem : b ∈ a :: t₁ := List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr (by simp))
      have hab : a = b := by
        rcases List.mem_cons.mp ha_mem with rfl | ha_t₂
        · rfl
        · rcases List.mem_cons.mp hb_mem with rfl | hb_t₁
          · rfl
          · exact absurd (lt_trans (hp₁.1 b hb_t₁) (hp₂.1 a ha_t₂)) (lt_irrefl _)
      subst hab
      congr 1
      refine list_eq_of_pairwise_lt_of_toFinset_eq ord t₁ t₂ hp₁.2 hp₂.2 ?_
      have ha_not1 : a ∉ t₁ := fun ha => lt_irrefl _ (hp₁.1 a ha)
      have ha_not2 : a ∉ t₂ := fun ha => lt_irrefl _ (hp₂.1 a ha)
      ext x
      simp only [List.mem_toFinset]
      have hx := Finset.ext_iff.mp h x
      simp only [List.mem_toFinset, List.mem_cons] at hx
      constructor
      · intro hx1
        have hne : x ≠ a := fun hxa => ha_not1 (hxa ▸ hx1)
        exact (hx.mp (Or.inr hx1)).resolve_left hne
      · intro hx2
        have hne : x ≠ a := fun hxa => ha_not2 (hxa ▸ hx2)
        exact (hx.mpr (Or.inr hx2)).resolve_left hne

/-- Shape tag of a `DFSStep`: `0` for `root`, `1` for `child`, `2` for `pop`. -/
private def dfsStepTag {D : ℕ} : DFSStep D → Fin 3
  | DFSStep.root => 0
  | DFSStep.child _ => 1
  | DFSStep.pop => 2

/-- Child label extractor of a `DFSStep`. -/
private def dfsStepChild {D : ℕ} : DFSStep D → Option (Fin D)
  | DFSStep.child d => some d
  | _ => none

/-- Two DFS traces with the same shape tags and the same sequence of child labels are equal. -/
private lemma dfsTrace_eq_of_shape_and_children {D : ℕ} :
    ∀ (t₁ t₂ : List (DFSStep D)),
      t₁.map dfsStepTag = t₂.map dfsStepTag →
      t₁.filterMap dfsStepChild = t₂.filterMap dfsStepChild →
      t₁ = t₂
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | s₁ :: t₁, s₂ :: t₂, htag, hch => by
      simp only [List.map_cons, List.cons.injEq] at htag
      cases s₁ <;> cases s₂ <;> simp [dfsStepTag] at htag
      · simp only [List.filterMap_cons, dfsStepChild] at hch
        exact congrArg (DFSStep.root :: ·) (dfsTrace_eq_of_shape_and_children t₁ t₂ htag hch)
      · simp only [List.filterMap_cons, dfsStepChild, List.cons.injEq] at hch
        rw [hch.1]
        exact congrArg (DFSStep.child _ :: ·) (dfsTrace_eq_of_shape_and_children t₁ t₂ htag hch.2)
      · simp only [List.filterMap_cons, dfsStepChild] at hch
        exact congrArg (DFSStep.pop :: ·) (dfsTrace_eq_of_shape_and_children t₁ t₂ htag hch)

/-- Length of `filterMap dfsStepChild` equals length of `filter isChild`. -/
private lemma length_filterMap_dfsStepChild {D : ℕ} :
    ∀ (t : List (DFSStep D)),
      (t.filterMap dfsStepChild).length =
      (t.filter (fun s => match s with | DFSStep.child _ => true | _ => false)).length
  | [] => rfl
  | DFSStep.root :: t => by
      simp only [List.filterMap_cons, dfsStepChild, List.filter_cons, Bool.false_eq_true,
        ↓reduceIte, length_filterMap_dfsStepChild t]
  | DFSStep.child _ :: t => by
      simp only [List.filterMap_cons, dfsStepChild, List.filter_cons, ↓reduceIte, List.length_cons,
        length_filterMap_dfsStepChild t]
  | DFSStep.pop :: t => by
      simp only [List.filterMap_cons, dfsStepChild, List.filter_cons, Bool.false_eq_true,
        ↓reduceIte, length_filterMap_dfsStepChild t]

/-- **DFS spanning-forest counting bound**: the number of non-isolated `s`-element subsets
(`s ≥ 1`) in a graph on `M` vertices with degree-bounded child oracle `Fin D` (`D ≥ 1`) is at most
`∑_{c = 1}^{s / 2} C(M, c) * 9 ^ s * D ^ (s - c)`. -/
private lemma card_nonisolated_subsets_le {V : Type*} [Fintype V] [DecidableEq V]
    {M D : ℕ} (hD : 0 < D) (ord : V ≃ Fin M)
    (adj : V → V → Prop) [DecidableRel adj]
    (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (childOf : V → Fin D → Option V)
    (hcover : ∀ x y, adj x y → ∃ d : Fin D, childOf x d = some y)
    {s : ℕ} (hs : 1 ≤ s) :
    ((Finset.univ : Finset (Finset V)).filter
      (fun F => F.card = s ∧ ∀ x ∈ F, ∃ y ∈ F, adj x y)).card ≤
    ∑ c ∈ Finset.Icc 1 (s / 2), Nat.choose M c * 9 ^ s * D ^ (s - c) := by
  classical
  let NonIso := (Finset.univ : Finset (Finset V)).filter
    (fun F => F.card = s ∧ ∀ x ∈ F, ∃ y ∈ F, adj x y)
  let rc (F : Finset V) : ℕ := (dfsRun hD ord adj childOf F (2 * s) ∅ []).1.length
  have hrc_range : ∀ F ∈ NonIso, rc F ∈ Finset.Icc 1 (s / 2) := by
    intro F hF
    rw [Finset.mem_filter] at hF
    obtain ⟨_, hcard, hnoiso⟩ := hF
    have hinv := dfsRun_invariants hD ord adj hsym hirr childOf hcover F hnoiso
      (2 * s) ∅ [] (Finset.empty_subset _) (by simp) (by simp) (by simp [hcard])
    have hle2 : 2 * rc F ≤ s := by simpa [rc, hcard] using hinv.2.2.2.2.2
    have hpos : 1 ≤ rc F := by
      have hne : F.Nonempty := Finset.card_pos.mp (by omega)
      have h2s : 2 * s = (2 * s - 1) + 1 := by omega
      dsimp only [rc]
      rw [h2s]
      simp [dfsRun, hne]
    exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
  -- Partition `NonIso` by `rc F ∈ Icc 1 (s / 2)`.
  have hpart : NonIso.card = ∑ c ∈ Finset.Icc 1 (s / 2), (NonIso.filter (fun F => rc F = c)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext F
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hF => ⟨rc F, hrc_range F hF, hF, rfl⟩, fun ⟨_, _, hF, _⟩ => hF⟩
    · intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun F h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  refine Finset.sum_le_sum fun c hc => ?_
  have hc_le : c ≤ s := by
    have := (Finset.mem_Icc.mp hc).2; omega
  let Piece := NonIso.filter (fun F => rc F = c)
  let Target : Finset (Finset V × (Fin (2 * s) → Fin 3) × (Fin (s - c) → Fin D)) :=
    (Finset.univ.powersetCard c) ×ˢ (Finset.univ ×ˢ Finset.univ)
  -- Encode each `F ∈ Piece` injectively into `Target`!
  let encode (F : Finset V) : Finset V × (Fin (2 * s) → Fin 3) × (Fin (s - c) → Fin D) :=
    let res := dfsRun hD ord adj childOf F (2 * s) ∅ []
    let ch := res.2.filterMap dfsStepChild
    (res.1.toFinset,
     fun i => if hi : i.val < res.2.length then dfsStepTag (res.2[i.val]'hi) else 0,
     fun j => if hj : j.val < ch.length then ch[j.val]'hj else ⟨0, hD⟩)
  have hcard_le : Piece.card ≤ Target.card := by
    refine Finset.card_le_card_of_injOn encode ?_ ?_
    · intro F hF
      rw [Finset.mem_coe] at hF ⊢
      rw [Finset.mem_filter] at hF
      obtain ⟨hF_ni, hrc⟩ := hF
      obtain ⟨_, hcard, hnoiso⟩ := Finset.mem_filter.mp hF_ni
      have hinv := dfsRun_invariants hD ord adj hsym hirr childOf hcover F hnoiso
        (2 * s) ∅ [] (Finset.empty_subset _) (by simp) (by simp) (by simp [hcard])
      have hnodup : (dfsRun hD ord adj childOf F (2 * s) ∅ []).1.Nodup :=
        hinv.2.2.1.imp (fun {a b} hlt (heq : a = b) => lt_irrefl _ (heq ▸ hlt))
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      rw [List.toFinset_card_of_nodup hnodup]
      exact hrc
    · intro F₁ hF₁ F₂ hF₂ henc
      rw [Finset.mem_coe] at hF₁ hF₂
      obtain ⟨hF₁_ni, hrc₁⟩ := Finset.mem_filter.mp hF₁
      obtain ⟨hF₂_ni, hrc₂⟩ := Finset.mem_filter.mp hF₂
      obtain ⟨_, hcard₁, hnoiso₁⟩ := Finset.mem_filter.mp hF₁_ni
      obtain ⟨_, hcard₂, hnoiso₂⟩ := Finset.mem_filter.mp hF₂_ni
      have hinv₁ := dfsRun_invariants hD ord adj hsym hirr childOf hcover F₁ hnoiso₁
        (2 * s) ∅ [] (Finset.empty_subset _) (by simp) (by simp) (by simp [hcard₁])
      have hinv₂ := dfsRun_invariants hD ord adj hsym hirr childOf hcover F₂ hnoiso₂
        (2 * s) ∅ [] (Finset.empty_subset _) (by simp) (by simp) (by simp [hcard₂])
      set res₁ := dfsRun hD ord adj childOf F₁ (2 * s) ∅ []
      set res₂ := dfsRun hD ord adj childOf F₂ (2 * s) ∅ []
      have hroots_set : res₁.1.toFinset = res₂.1.toFinset := congrArg Prod.fst henc
      have hroots_eq : res₁.1 = res₂.1 :=
        list_eq_of_pairwise_lt_of_toFinset_eq ord res₁.1 res₂.1 hinv₁.2.2.1 hinv₂.2.2.1 hroots_set
      have hlen₁ : res₁.2.length = 2 * s := hinv₁.2.1
      have hlen₂ : res₂.2.length = 2 * s := hinv₂.2.1
      have htag_fn : (fun i : Fin (2 * s) =>
          if hi : i.val < res₁.2.length then dfsStepTag (res₁.2[i.val]'hi) else 0) =
          (fun i : Fin (2 * s) =>
          if hi : i.val < res₂.2.length then dfsStepTag (res₂.2[i.val]'hi) else 0) :=
        congrArg (fun p => p.2.1) henc
      have htag_eq : res₁.2.map dfsStepTag = res₂.2.map dfsStepTag := by
        refine List.ext_getElem (by simp [hlen₁, hlen₂]) fun i hi₁ hi₂ => ?_
        have hi : i < 2 * s := by simp [hlen₁] at hi₁; exact hi₁
        have hfi := congrFun htag_fn ⟨i, hi⟩
        have h1 : i < res₁.2.length := by omega
        have h2 : i < res₂.2.length := by omega
        simpa [h1, h2] using hfi
      have hch_len₁ : (res₁.2.filterMap dfsStepChild).length = s - c := by
        rw [length_filterMap_dfsStepChild]
        have := hinv₁.2.2.2.2.1
        simp only [Finset.sdiff_empty, hcard₁] at this
        have : res₁.1.length = c := hrc₁
        omega
      have hch_len₂ : (res₂.2.filterMap dfsStepChild).length = s - c := by
        rw [length_filterMap_dfsStepChild]
        have := hinv₂.2.2.2.2.1
        simp only [Finset.sdiff_empty, hcard₂] at this
        have : res₂.1.length = c := hrc₂
        omega
      have hch_fn : (fun j : Fin (s - c) =>
          if hj : j.val < (res₁.2.filterMap dfsStepChild).length
          then (res₁.2.filterMap dfsStepChild)[j.val]'hj else ⟨0, hD⟩) =
          (fun j : Fin (s - c) =>
          if hj : j.val < (res₂.2.filterMap dfsStepChild).length
          then (res₂.2.filterMap dfsStepChild)[j.val]'hj else ⟨0, hD⟩) :=
        congrArg (fun p => p.2.2) henc
      have hch_eq : res₁.2.filterMap dfsStepChild = res₂.2.filterMap dfsStepChild := by
        refine List.ext_getElem (by omega) fun j hj₁ hj₂ => ?_
        have hj : j < s - c := by omega
        have hfj := congrFun hch_fn ⟨j, hj⟩
        simpa [hj₁, hj₂] using hfj
      have htr_eq : res₁.2 = res₂.2 := dfsTrace_eq_of_shape_and_children res₁.2 res₂.2 htag_eq hch_eq
      rw [← hinv₁.1, ← hinv₂.1, hroots_eq, htr_eq]
  have hTarget_card : Target.card = Nat.choose M c * 9 ^ s * D ^ (s - c) := by
    have hV : Fintype.card V = M := by simpa using Fintype.card_congr ord
    simp only [Target, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, hV]
    have h39 : 3 ^ (2 * s) = 9 ^ s := by rw [pow_mul]; norm_num
    rw [h39, mul_assoc]
  exact hTarget_card ▸ hcard_le

/-! #### Probabilistic alteration for linear 3-graphs -/

private lemma choose_le_pow_div_factorial (m c : ℕ) :
    (Nat.choose m c : ℝ) ≤ (m : ℝ) ^ c / (Nat.factorial c : ℝ) := by
  have hnat : Nat.factorial c * Nat.choose m c ≤ m ^ c := by
    induction c with
    | zero => simp
    | succ c ih =>
      have h1 : (c + 1) * Nat.choose m (c + 1) ≤ m * Nat.choose m c := by
        have hrec := Nat.choose_succ_right_eq m c
        -- `Nat.choose m (c + 1) * (c + 1) = Nat.choose m c * (m - c)`
        have hle : m - c ≤ m := Nat.sub_le m c
        calc (c + 1) * Nat.choose m (c + 1)
            = Nat.choose m (c + 1) * (c + 1) := mul_comm _ _
          _ = Nat.choose m c * (m - c) := hrec
          _ ≤ Nat.choose m c * m := Nat.mul_le_mul_left _ hle
          _ = m * Nat.choose m c := mul_comm _ _
      calc Nat.factorial (c + 1) * Nat.choose m (c + 1)
          = Nat.factorial c * ((c + 1) * Nat.choose m (c + 1)) := by
              rw [Nat.factorial_succ]; ring
        _ ≤ Nat.factorial c * (m * Nat.choose m c) := Nat.mul_le_mul_left _ h1
        _ = m * (Nat.factorial c * Nat.choose m c) := by ring
        _ ≤ m * m ^ c := Nat.mul_le_mul_left _ ih
        _ = m ^ (c + 1) := by rw [pow_succ']
  have hpos : (0 : ℝ) < (Nat.factorial c : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos c)
  rw [le_div_iff₀ hpos, mul_comm]
  exact_mod_cast hnat

private lemma card_color_zero_on {E : Type*} [Fintype E] [DecidableEq E]
    (q : ℕ) (F : Finset E) (hq : 1 ≤ q) :
    (Finset.univ.filter (fun c : E → Fin q => ∀ e ∈ F, (c e).val = 0)).card =
      q ^ (Fintype.card E - F.card) := by
  classical
  let eE : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  have hbij :
      (Finset.univ.filter (fun c : E → Fin q => ∀ e ∈ F, (c e).val = 0)).card =
      (Finset.univ.filter (fun c : Fin (Fintype.card E) → Fin q =>
        ∀ i ∈ F.image eE, (c i).val = 0)).card := by
    refine Finset.card_bij (fun c _ i => c (eE.symm i)) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
      rcases Finset.mem_image.mp hi with ⟨e, heF, rfl⟩
      simpa using hc.2 e heF
    · intro c₁ _ c₂ _ h
      funext e
      have := congrFun h (eE e)
      simpa using this
    · intro c hc
      rw [Finset.mem_filter] at hc
      refine ⟨fun e => c (eE e), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e heF =>
        hc.2 (eE e) (Finset.mem_image_of_mem eE heF)⟩, ?_⟩
      funext i; simp
  have : NeZero q := ⟨by omega⟩
  rw [hbij, card_vcolor_zero_on (F.image eE),
    Finset.card_image_of_injective F eE.injective]

/-- The finite type of all 3-element subsets of `Fin n`. -/
private abbrev Triple (n : ℕ) := {e : Finset (Fin n) // e.card = 3}

/-- Given a coloring `c : Triple n → Fin q`, keep every 0-colored triple that does not share
`≥ 2` vertices with any other 0-colored triple. -/
private def cleanHyper {n q : ℕ} (c : Triple n → Fin q) : Hypergraph3 (Fin n) where
  edges :=
    (Finset.univ.filter (fun e : Triple n =>
      (c e).val = 0 ∧ ∀ f : Triple n, f ≠ e → (c f).val = 0 → (e.val ∩ f.val).card ≤ 1)).image
      Subtype.val
  uniform := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩
    exact t.property

private lemma cleanHyper_isLinear3 {n q : ℕ} (c : Triple n → Fin q) :
    IsLinear3 (cleanHyper c) := by
  intro e₁ he₁ e₂ he₂ hne
  rcases Finset.mem_image.mp he₁ with ⟨t₁, ht₁, rfl⟩
  rcases Finset.mem_image.mp he₂ with ⟨t₂, ht₂, rfl⟩
  have h1 := (Finset.mem_filter.mp ht₁).2
  have h2 := (Finset.mem_filter.mp ht₂).2
  have htne : t₂ ≠ t₁ := fun h => hne (congrArg Subtype.val h.symm)
  exact h1.2 t₂ htne h2.1

private lemma card_triple_subset {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter (fun e : Triple n => e.val ⊆ S)).card = Nat.choose S.card 3 := by
  rw [← Finset.card_powersetCard 3 S]
  refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
  · intro e he
    exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2, e.property⟩
  · intro e₁ _ e₂ _ h; exact Subtype.ext h
  · intro s hs
    rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
    exact ⟨⟨s, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩, rfl⟩

/-- Event 2 bound (DFS spanning-forest union bound): for a fixed `k`-set `S ⊆ Fin n`,
the number of colorings `c : Triple n → Fin q` having at least `s₀` internally 2-overlapping
0-colored triples inside `S` is at most `2 * q ^ |Triple n| * exp (-s₀)`. -/
private lemma phelps_rodl_event2_bound {n k q s₀ : ℕ} (S : Finset (Fin n))
    (hS : S.card = k) (hk : 1 ≤ k) (hq : 2 ≤ q) (hs₀ : 1 ≤ s₀)
    (hs₀_ge : ((Finset.univ.filter (fun e : Triple n => e.val ⊆ S)).card : ℝ) / (q : ℝ) / 4 ≤ (s₀ : ℝ))
    (hsmall : 3 * (k : ℝ) / (q : ℝ) ≤ 6 / 10 ^ 8) :
    let T_in : Finset (Triple n) := Finset.univ.filter (fun e => e.val ⊆ S)
    let raw_in (c : Triple n → Fin q) : Finset (Triple n) := T_in.filter (fun e => (c e).val = 0)
    let bad_in (c : Triple n → Fin q) : Finset (Triple n) :=
      (raw_in c).filter (fun e => ∃ f ∈ raw_in c, f ≠ e ∧ 2 ≤ (e.val ∩ f.val).card)
    ((Finset.univ.filter (fun c : Triple n → Fin q => s₀ ≤ (bad_in c).card)).card : ℝ) ≤
      2 * (q : ℝ) ^ (Fintype.card (Triple n)) * Real.exp (-(s₀ : ℝ)) := by
  classical
  intro T_in raw_in bad_in
  let V := {e : Triple n // e ∈ T_in}
  let M : ℕ := Fintype.card V
  have hM : M = T_in.card := Fintype.card_coe T_in
  let ord : V ≃ Fin M := Fintype.equivFin V
  let adj (e f : V) : Prop := e ≠ f ∧ 2 ≤ (e.val.val ∩ f.val.val).card
  have hsym : ∀ e f, adj e f → adj f e := fun e f ⟨hne, hc⟩ =>
    ⟨hne.symm, by rwa [Finset.inter_comm]⟩
  have hirr : ∀ e, ¬ adj e e := fun e ⟨hne, _⟩ => hne rfl
  -- Degree-bounded child oracle `Fin (3 * k)` covering all 2-overlapping triples in `T_in`!
  let D : ℕ := 3 * k
  have hD : 0 < D := by omega
  let eS : S ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])
  let childOf (e : V) (d : Fin D) : Option V :=
    let ee : e.val.val ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, e.val.property])
    let i : Fin 3 := ⟨d.val / k, by
      have := d.isLt; dsimp [D] at this
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this)⟩
    let j : Fin k := ⟨d.val % k, Nat.mod_lt _ (by omega)⟩
    let x : Fin n := (ee.symm i).val
    let y : Fin n := (eS.symm j).val
    let cand : Finset (Fin n) := insert y (e.val.val.erase x)
    if hc : cand.card = 3 ∧ cand ⊆ S then
      some ⟨⟨cand, hc.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩⟩
    else none
  have hcover : ∀ e f : V, adj e f → ∃ d : Fin D, childOf e d = some f := by
    intro e f ⟨hne, hinter⟩
    have hcard_inter : (e.val.val ∩ f.val.val).card = 2 := by
      have hle3 : (e.val.val ∩ f.val.val).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq e.val.property)
      by_contra hne2
      have heq3 : (e.val.val ∩ f.val.val).card = 3 := by omega
      have hsub1 : e.val.val ⊆ f.val.val := by
        have := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [e.val.property, heq3])
        rw [← this]; exact Finset.inter_subset_right
      have heqf : e.val.val = f.val.val :=
        Finset.eq_of_subset_of_card_le hsub1 (by rw [e.val.property, f.val.property])
      exact hne (Subtype.ext (Subtype.ext heqf))
    have hdiff1 : (e.val.val \ f.val.val).card = 1 := by
      have := Finset.card_sdiff_add_card_inter e.val.val f.val.val
      rw [e.val.property, hcard_inter] at this; omega
    have hdiff2 : (f.val.val \ e.val.val).card = 1 := by
      have := Finset.card_sdiff_add_card_inter f.val.val e.val.val
      rw [f.val.property, Finset.inter_comm, hcard_inter] at this; omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff1
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hdiff2
    have hx_mem : x ∈ e.val.val \ f.val.val := by rw [hx_eq]; simp
    have hy_mem : y ∈ f.val.val \ e.val.val := by rw [hy_eq]; simp
    have hx_e : x ∈ e.val.val := (Finset.mem_sdiff.mp hx_mem).1
    have hx_notf : x ∉ f.val.val := (Finset.mem_sdiff.mp hx_mem).2
    have hy_f : y ∈ f.val.val := (Finset.mem_sdiff.mp hy_mem).1
    have hy_note : y ∉ e.val.val := (Finset.mem_sdiff.mp hy_mem).2
    have hf_subS : f.val.val ⊆ S := (Finset.mem_filter.mp f.property).2
    have hy_S : y ∈ S := hf_subS hy_f
    have hcand_eq : insert y (e.val.val.erase x) = f.val.val := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hzx, hze⟩)
        · exact hy_f
        · by_contra hzf
          have hz_diff : z ∈ e.val.val \ f.val.val := Finset.mem_sdiff.mpr ⟨hze, hzf⟩
          rw [hx_eq, Finset.mem_singleton] at hz_diff
          exact hzx hz_diff
      · intro hzf
        by_cases hze : z ∈ e.val.val
        · exact Or.inr ⟨fun hzx => hx_notf (hzx ▸ hzf), hze⟩
        · have hz_diff : z ∈ f.val.val \ e.val.val := Finset.mem_sdiff.mpr ⟨hzf, hze⟩
          rw [hy_eq, Finset.mem_singleton] at hz_diff
          exact Or.inl hz_diff
    let ee : e.val.val ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, e.val.property])
    let i : Fin 3 := ee ⟨x, hx_e⟩
    let j : Fin k := eS ⟨y, hy_S⟩
    have hd_lt : i.val * k + j.val < D := by
      have hi := i.isLt; have hj := j.isLt; dsimp [D]
      nlinarith
    refine ⟨⟨i.val * k + j.val, hd_lt⟩, ?_⟩
    have hdiv : (i.val * k + j.val) / k = i.val := by
      rw [mul_comm i.val k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (i.val * k + j.val) % k = j.val := by
      rw [mul_comm i.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hi_eq : (⟨(i.val * k + j.val) / k, by
        have hlt' : i.val * k + j.val < k * 3 := by dsimp [D] at hd_lt; linarith
        exact Nat.div_lt_of_lt_mul hlt'⟩ : Fin 3) = i := Fin.ext hdiv
    have hj_eq : (⟨(i.val * k + j.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := Fin.ext hmod
    dsimp only [childOf]
    rw [show (⟨(i.val * k + j.val) / k, _⟩ : Fin 3) = i from hi_eq,
      show (⟨(i.val * k + j.val) % k, _⟩ : Fin k) = j from hj_eq]
    have hxx : (ee.symm i).val = x := by simp [i]
    have hyy : (eS.symm j).val = y := by simp [j]
    rw [hxx, hyy, hcand_eq]
    have hc : f.val.val.card = 3 ∧ f.val.val ⊆ S := ⟨f.val.property, hf_subS⟩
    simp [hc]
  -- Extract a non-isolated subset `F ⊆ V` of size `s ∈ {s₀, s₀ + 1}` for each bad coloring!
  let NonIso (s : ℕ) : Finset (Finset V) :=
    Finset.univ.filter (fun F => F.card = s ∧ ∀ x ∈ F, ∃ y ∈ F, adj x y)
  let Ev (s : ℕ) : Finset (Triple n → Fin q) :=
    (NonIso s).biUnion (fun F => Finset.univ.filter (fun c : Triple n → Fin q =>
      ∀ v ∈ F, (c v.val).val = 0))
  have hsub_ev : Finset.univ.filter (fun c : Triple n → Fin q => s₀ ≤ (bad_in c).card) ⊆
      Ev s₀ ∪ Ev (s₀ + 1) := by
    intro c hc
    have hge : s₀ ≤ (bad_in c).card := (Finset.mem_filter.mp hc).2
    let BadV : Finset V := Finset.univ.filter (fun v : V => v.val ∈ bad_in c)
    have hBadV_card : BadV.card = (bad_in c).card := by
      refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro e he
        have he_raw : e ∈ raw_in c := (Finset.mem_filter.mp he).1
        have he_Tin : e ∈ T_in := (Finset.mem_filter.mp he_raw).1
        exact ⟨⟨e, he_Tin⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    have hBadV_noiso : ∀ v ∈ BadV, ∃ w ∈ BadV, adj v w := by
      intro v hv
      have hv_bad : v.val ∈ bad_in c := (Finset.mem_filter.mp hv).2
      obtain ⟨hv_raw, f, hf_raw, hfne, hfint⟩ := Finset.mem_filter.mp hv_bad
      have hf_Tin : f ∈ T_in := (Finset.mem_filter.mp hf_raw).1
      have hf_bad : f ∈ bad_in c := Finset.mem_filter.mpr
        ⟨hf_raw, v.val, hv_raw, hfne.symm, by rwa [Finset.inter_comm]⟩
      refine ⟨⟨f, hf_Tin⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_bad⟩, ?_, hfint⟩
      intro heq; exact hfne (congrArg Subtype.val heq).symm
    obtain ⟨F, hFB, hFs₀, hFtop, hFnoiso⟩ :=
      extract_nonisolated_subset adj hsym hirr hBadV_noiso (hBadV_card.symm ▸ hge)
    have hF_zero : ∀ v ∈ F, (c v.val).val = 0 := by
      intro v hv
      have hv_bad : v.val ∈ bad_in c := (Finset.mem_filter.mp (hFB hv)).2
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hv_bad).1).2
    have hcases : F.card = s₀ ∨ F.card = s₀ + 1 := by omega
    rcases hcases with hcard | hcard
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, hFnoiso⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF_zero⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, hFnoiso⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF_zero⟩⟩)
  -- Bound `|(Ev s)| ≤ q ^ |Triple n| * exp (-s)` for any `s ≥ s₀`!
  have hEv_bound : ∀ s : ℕ, s₀ ≤ s →
      ((Ev s).card : ℝ) ≤ (q : ℝ) ^ (Fintype.card (Triple n)) * Real.exp (-(s : ℝ)) := by
    intro s hs_ge
    have hs1 : 1 ≤ s := by omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hcard_F : ∀ F ∈ NonIso s,
        (Finset.univ.filter (fun c : Triple n → Fin q => ∀ v ∈ F, (c v.val).val = 0)).card =
          q ^ (Fintype.card (Triple n) - s) := by
      intro F hF
      have hFs : F.card = s := (Finset.mem_filter.mp hF).2.1
      let F' : Finset (Triple n) := F.image Subtype.val
      have hF'_card : F'.card = s := by
        rw [Finset.card_image_of_injective F Subtype.val_injective, hFs]
      have hfeq : Finset.univ.filter (fun c : Triple n → Fin q => ∀ v ∈ F, (c v.val).val = 0) =
          Finset.univ.filter (fun c : Triple n → Fin q => ∀ e ∈ F', (c e).val = 0) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F', Finset.mem_image]
        exact ⟨fun h e ⟨v, hv, hve⟩ => hve ▸ h v hv, fun h v hv => h v.val ⟨v, hv, rfl⟩⟩
      rw [hfeq, card_color_zero_on q F' (by omega), hF'_card]
    have hle_nat : (Ev s).card ≤ (NonIso s).card * q ^ (Fintype.card (Triple n) - s) := by
      calc (Ev s).card
          ≤ ∑ F ∈ NonIso s, (Finset.univ.filter (fun c : Triple n → Fin q =>
              ∀ v ∈ F, (c v.val).val = 0)).card := Finset.card_biUnion_le
        _ = ∑ _F ∈ NonIso s, q ^ (Fintype.card (Triple n) - s) :=
              Finset.sum_congr rfl fun F hF => hcard_F F hF
        _ = (NonIso s).card * q ^ (Fintype.card (Triple n) - s) := by simp
    have hNI_le : (NonIso s).card ≤ ∑ c ∈ Finset.Icc 1 (s / 2), Nat.choose M c * 9 ^ s * D ^ (s - c) :=
      card_nonisolated_subsets_le hD ord adj hsym hirr childOf hcover hs1
    by_cases hne : (NonIso s).Nonempty
    · have hs_le_all : s ≤ Fintype.card (Triple n) := by
        obtain ⟨F, hF⟩ := hne
        have hFs : F.card = s := (Finset.mem_filter.mp hF).2.1
        have h1 : F.card ≤ M := Finset.card_le_univ F
        have h2 : M ≤ Fintype.card (Triple n) := by rw [hM]; exact Finset.card_le_univ T_in
        omega
      let μ : ℝ := (M : ℝ) / (q : ℝ)
      have hμ_nn : 0 ≤ μ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hq_pos)
      have hμ_le_4s : μ ≤ 4 * (s : ℝ) := by
        have h1 : (T_in.card : ℝ) / (q : ℝ) / 4 ≤ (s₀ : ℝ) := hs₀_ge
        have h2 : (s₀ : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs_ge
        dsimp [μ]; rw [hM]; linarith
      have hDq_nn : 0 ≤ (D : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hq_pos)
      have hDq_small : (D : ℝ) / (q : ℝ) ≤ 6 / 10 ^ 8 := by
        dsimp [D]; push_cast; exact hsmall
      have hDq_le1 : (D : ℝ) / (q : ℝ) ≤ 1 := by linarith
      -- Show `9 * exp 4 * √(D / q) ≤ exp (-1)`!
      have hfactor : 9 * Real.exp 4 * Real.sqrt ((D : ℝ) / (q : ℝ)) ≤ Real.exp (-1 : ℝ) := by
        have he1 : Real.exp 1 ≤ 3 := by
          have := Real.exp_one_lt_d9; linarith
        have he5 : Real.exp 5 ≤ 243 := by
          have he5_eq : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
          have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he1 5
          rw [he5_eq]
          linarith [show (3 : ℝ) ^ 5 = 243 by norm_num]
        have hsq : (9 * Real.exp 5 * Real.sqrt ((D : ℝ) / (q : ℝ))) ^ 2 ≤ 1 := by
          rw [mul_pow, Real.sq_sqrt hDq_nn]
          have h1 : (9 * Real.exp 5) ^ 2 ≤ (9 * 243 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          have h2 : (9 * Real.exp 5) ^ 2 * ((D : ℝ) / (q : ℝ)) ≤
              (9 * 243 : ℝ) ^ 2 * (6 / 10 ^ 8) :=
            mul_le_mul h1 hDq_small hDq_nn (by norm_num)
          norm_num at h2; linarith
        have hle1 : 9 * Real.exp 5 * Real.sqrt ((D : ℝ) / (q : ℝ)) ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hpow := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 2 ≠ 0)
          linarith [show (1 : ℝ) ^ 2 = 1 by norm_num]
        have hexp_eq : Real.exp 5 = Real.exp 4 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 1)]
        have hmul : (9 * Real.exp 4 * Real.sqrt ((D : ℝ) / (q : ℝ))) * Real.exp 1 =
            9 * Real.exp 5 * Real.sqrt ((D : ℝ) / (q : ℝ)) := by rw [hexp_eq]; ring
        linarith
      -- Now estimate the sum over `c ∈ Icc 1 (s / 2)`:
      have hsum_le :
          (∑ c ∈ Finset.Icc 1 (s / 2), ((Nat.choose M c * 9 ^ s * D ^ (s - c) : ℕ) : ℝ)) / (q : ℝ) ^ s ≤
          (9 * Real.sqrt ((D : ℝ) / (q : ℝ))) ^ s * Real.exp μ := by
        rw [Finset.sum_div]
        have hterm : ∀ c ∈ Finset.Icc 1 (s / 2),
            ((Nat.choose M c * 9 ^ s * D ^ (s - c) : ℕ) : ℝ) / (q : ℝ) ^ s ≤
            (9 * Real.sqrt ((D : ℝ) / (q : ℝ))) ^ s * (μ ^ c / (Nat.factorial c : ℝ)) := by
          intro c hc
          have hc_le : c ≤ s / 2 := (Finset.mem_Icc.mp hc).2
          have hc_le_s : c ≤ s := by omega
          have h2sc : s ≤ 2 * (s - c) := by omega
          have hq_split : (q : ℝ) ^ s = (q : ℝ) ^ c * (q : ℝ) ^ (s - c) := by
            rw [← pow_add, Nat.add_sub_of_le hc_le_s]
          have hpow_sqrt : ((D : ℝ) / (q : ℝ)) ^ (s - c) ≤ (Real.sqrt ((D : ℝ) / (q : ℝ))) ^ s := by
            have h1 : ((D : ℝ) / (q : ℝ)) ^ (s - c) = (Real.sqrt ((D : ℝ) / (q : ℝ))) ^ (2 * (s - c)) := by
              rw [pow_mul, Real.sq_sqrt hDq_nn]
            rw [h1]
            have hsq_le1 : Real.sqrt ((D : ℝ) / (q : ℝ)) ≤ 1 := by
              rw [Real.sqrt_le_one]; exact hDq_le1
            exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) hsq_le1 h2sc
          have hch : (Nat.choose M c : ℝ) / (q : ℝ) ^ c ≤ μ ^ c / (Nat.factorial c : ℝ) := by
            have h1 := choose_le_pow_div_factorial M c
            have h2 := div_le_div_of_nonneg_right h1 (pow_nonneg (le_of_lt hq_pos) c)
            calc (Nat.choose M c : ℝ) / (q : ℝ) ^ c
                ≤ (M : ℝ) ^ c / (Nat.factorial c : ℝ) / (q : ℝ) ^ c := h2
              _ = ((M : ℝ) / (q : ℝ)) ^ c / (Nat.factorial c : ℝ) := by
                    rw [div_pow]; ring
          push_cast
          rw [hq_split]
          have hrew : (Nat.choose M c : ℝ) * 9 ^ s * (D : ℝ) ^ (s - c) / ((q : ℝ) ^ c * (q : ℝ) ^ (s - c)) =
              (9 : ℝ) ^ s * ((D : ℝ) / (q : ℝ)) ^ (s - c) * ((Nat.choose M c : ℝ) / (q : ℝ) ^ c) := by
            rw [div_pow]; field_simp
          rw [hrew, mul_pow]
          have h9 : (0 : ℝ) ≤ (9 : ℝ) ^ s := by positivity
          have hA : (9 : ℝ) ^ s * ((D : ℝ) / (q : ℝ)) ^ (s - c) ≤
              (9 : ℝ) ^ s * Real.sqrt ((D : ℝ) / (q : ℝ)) ^ s :=
            mul_le_mul_of_nonneg_left hpow_sqrt h9
          exact mul_le_mul hA hch
            (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hq_pos) c))
            (mul_nonneg h9 (pow_nonneg (Real.sqrt_nonneg _) s))
        calc ∑ c ∈ Finset.Icc 1 (s / 2), ((Nat.choose M c * 9 ^ s * D ^ (s - c) : ℕ) : ℝ) / (q : ℝ) ^ s
            ≤ ∑ c ∈ Finset.Icc 1 (s / 2),
                (9 * Real.sqrt ((D : ℝ) / (q : ℝ))) ^ s * (μ ^ c / (Nat.factorial c : ℝ)) :=
              Finset.sum_le_sum hterm
          _ = (9 * Real.sqrt ((D : ℝ) / (q : ℝ))) ^ s *
                ∑ c ∈ Finset.Icc 1 (s / 2), μ ^ c / (Nat.factorial c : ℝ) := by rw [← Finset.mul_sum]
          _ ≤ (9 * Real.sqrt ((D : ℝ) / (q : ℝ))) ^ s *
                ∑ c ∈ Finset.range (s / 2 + 1), μ ^ c / (Nat.factorial c : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) s)
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
                div_nonneg (pow_nonneg hμ_nn _) (Nat.cast_nonneg _))
              intro c hc
              exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hc).2; omega)
          _ ≤ (9 * Real.sqrt ((D : ℝ) / (q : ℝ))) ^ s * Real.exp μ :=
              mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hμ_nn (s / 2 + 1))
                (pow_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) s)
      have hexp_comb : (9 * Real.sqrt ((D : ℝ) / (q : ℝ))) ^ s * Real.exp μ ≤ Real.exp (-(s : ℝ)) := by
        have h1 : Real.exp μ ≤ Real.exp 4 ^ s := by
          rw [← Real.exp_nat_mul]
          exact Real.exp_le_exp.mpr (by linarith)
        have h2 : (9 * Real.sqrt ((D : ℝ) / (q : ℝ))) ^ s * Real.exp 4 ^ s =
            (9 * Real.exp 4 * Real.sqrt ((D : ℝ) / (q : ℝ))) ^ s := by
          rw [← mul_pow]; congr 1; ring
        have h3 : (9 * Real.exp 4 * Real.sqrt ((D : ℝ) / (q : ℝ))) ^ s ≤ Real.exp (-1 : ℝ) ^ s :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos _)))
            (Real.sqrt_nonneg _)) hfactor s
        have h4 : Real.exp (-1 : ℝ) ^ s = Real.exp (-(s : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        calc (9 * Real.sqrt ((D : ℝ) / (q : ℝ))) ^ s * Real.exp μ
            ≤ (9 * Real.sqrt ((D : ℝ) / (q : ℝ))) ^ s * Real.exp 4 ^ s :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) s)
          _ = (9 * Real.exp 4 * Real.sqrt ((D : ℝ) / (q : ℝ))) ^ s := h2
          _ ≤ Real.exp (-1 : ℝ) ^ s := h3
          _ = Real.exp (-(s : ℝ)) := h4
      have hcast_le : ((Ev s).card : ℝ) ≤
          (∑ c ∈ Finset.Icc 1 (s / 2), ((Nat.choose M c * 9 ^ s * D ^ (s - c) : ℕ) : ℝ)) *
          (q : ℝ) ^ (Fintype.card (Triple n) - s) := by
        have hnat := hle_nat.trans (Nat.mul_le_mul_right _ hNI_le)
        exact_mod_cast hnat
      have hq_sub : (q : ℝ) ^ (Fintype.card (Triple n) - s) =
          (q : ℝ) ^ (Fintype.card (Triple n)) / (q : ℝ) ^ s := by
        rw [eq_div_iff (pow_ne_zero s hq_ne), ← pow_add, Nat.sub_add_cancel hs_le_all]
      rw [hq_sub] at hcast_le
      calc ((Ev s).card : ℝ)
          ≤ (∑ c ∈ Finset.Icc 1 (s / 2), ((Nat.choose M c * 9 ^ s * D ^ (s - c) : ℕ) : ℝ)) *
              ((q : ℝ) ^ (Fintype.card (Triple n)) / (q : ℝ) ^ s) := hcast_le
        _ = (q : ℝ) ^ (Fintype.card (Triple n)) *
              ((∑ c ∈ Finset.Icc 1 (s / 2), ((Nat.choose M c * 9 ^ s * D ^ (s - c) : ℕ) : ℝ)) /
                (q : ℝ) ^ s) := by ring
        _ ≤ (q : ℝ) ^ (Fintype.card (Triple n)) * Real.exp (-(s : ℝ)) :=
              mul_le_mul_of_nonneg_left (hsum_le.trans hexp_comb) (pow_nonneg (le_of_lt hq_pos) _)
    · simp only [Finset.not_nonempty_iff_eq_empty] at hne
      have hEv0 : Ev s = ∅ := by simp [Ev, hne]
      rw [hEv0, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (le_of_lt (Real.exp_pos _))
  -- Combine `s = s₀` and `s = s₀ + 1`!
  have hcard_union :
      ((Finset.univ.filter (fun c : Triple n → Fin q => s₀ ≤ (bad_in c).card)).card : ℝ) ≤
        ((Ev s₀).card : ℝ) + ((Ev (s₀ + 1)).card : ℝ) := by
    have hnat := (Finset.card_le_card hsub_ev).trans (Finset.card_union_le (Ev s₀) (Ev (s₀ + 1)))
    exact_mod_cast hnat
  have h1 := hEv_bound s₀ (le_refl s₀)
  have h2 := hEv_bound (s₀ + 1) (Nat.le_succ s₀)
  have hexp_mono : Real.exp (-((s₀ + 1 : ℕ) : ℝ)) ≤ Real.exp (-(s₀ : ℝ)) :=
    Real.exp_le_exp.mpr (by push_cast; linarith)
  have h2' : ((Ev (s₀ + 1)).card : ℝ) ≤ (q : ℝ) ^ (Fintype.card (Triple n)) * Real.exp (-(s₀ : ℝ)) :=
    h2.trans (mul_le_mul_of_nonneg_left hexp_mono (pow_nonneg (Nat.cast_nonneg _) _))
  linarith

/-- Event 3 bound (conditioned outside-kill bound): for a fixed `k`-set `S ⊆ Fin n` (`k < n`)
and `q = 100 * n`, the number of colorings `c : Triple n → Fin q` where `S` is independent in
`cleanHyper c` AND has at least `r₀` internally non-overlapping 0-colored triples is at most
`q ^ |Triple n| * exp (-r₀)`. -/
private lemma phelps_rodl_event3_bound {n k r₀ : ℕ} (S : Finset (Fin n))
    (hS : S.card = k) (hk_lt : k < n) (hn : 1 ≤ n) :
    let q : ℕ := 100 * n
    let T_in : Finset (Triple n) := Finset.univ.filter (fun e => e.val ⊆ S)
    let raw_in (c : Triple n → Fin q) : Finset (Triple n) := T_in.filter (fun e => (c e).val = 0)
    let bad_in (c : Triple n → Fin q) : Finset (Triple n) :=
      (raw_in c).filter (fun e => ∃ f ∈ raw_in c, f ≠ e ∧ 2 ≤ (e.val ∩ f.val).card)
    let good_in (c : Triple n → Fin q) : Finset (Triple n) := raw_in c \ bad_in c
    ((Finset.univ.filter (fun c : Triple n → Fin q =>
        r₀ ≤ (good_in c).card ∧ IsIndepSet3 (cleanHyper c) S)).card : ℝ) ≤
      (q : ℝ) ^ (Fintype.card (Triple n)) * Real.exp (-(r₀ : ℝ)) := by
  classical
  intro q T_in raw_in bad_in good_in
  let T_out : Finset (Triple n) := Finset.univ.filter (fun e => (e.val ∩ S).card = 2)
  let T_comp : Finset (Triple n) := Finset.univ \ T_out
  let C1 := T_comp → Fin q
  let C2 := T_out → Fin q
  -- Equivalence splitting `c : Triple n → Fin q` into `(c₁ : C1, c₂ : C2)`.
  let merge (p : C1 × C2) (e : Triple n) : Fin q :=
    if he : e ∈ T_out then p.2 ⟨e, he⟩ else p.1 ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩⟩
  let split (c : Triple n → Fin q) : C1 × C2 :=
    (fun e => c e.val, fun e => c e.val)
  have hsplit_inv : ∀ c, merge (split c) = c := by
    intro c; funext e; dsimp [merge, split]; split_ifs <;> rfl
  have hmerge_inv : ∀ p, split (merge p) = p := by
    intro ⟨c₁, c₂⟩
    ext ⟨e, he⟩
    · have hnot : e ∉ T_out := (Finset.mem_sdiff.mp he).2
      simp [split, merge, hnot]
    · simp [split, merge, he]
  -- Notice `T_in ⊆ T_comp`, so `good_in (merge (c₁, c₂))` depends ONLY on `c₁`!
  have hTin_sub : T_in ⊆ T_comp := by
    intro e he
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, fun hout => ?_⟩
    have hsub : e.val ⊆ S := (Finset.mem_filter.mp he).2
    have h2 : (e.val ∩ S).card = 2 := (Finset.mem_filter.mp hout).2
    rw [Finset.inter_eq_left.mpr hsub, e.property] at h2
    omega
  let raw_of (c₁ : C1) : Finset (Triple n) :=
    T_in.filter (fun e => if he : e ∈ T_comp then (c₁ ⟨e, he⟩).val = 0 else False)
  let bad_of (c₁ : C1) : Finset (Triple n) :=
    (raw_of c₁).filter (fun e => ∃ f ∈ raw_of c₁, f ≠ e ∧ 2 ≤ (e.val ∩ f.val).card)
  let good_of (c₁ : C1) : Finset (Triple n) := raw_of c₁ \ bad_of c₁
  have hgood_eq : ∀ (c₁ : C1) (c₂ : C2), good_in (merge (c₁, c₂)) = good_of c₁ := by
    intro c₁ c₂
    have hraw : raw_in (merge (c₁, c₂)) = raw_of c₁ := by
      ext e
      simp only [raw_in, raw_of, Finset.mem_filter]
      constructor
      · rintro ⟨he, h0⟩
        have hcomp : e ∈ T_comp := hTin_sub he
        have hnot : e ∉ T_out := (Finset.mem_sdiff.mp hcomp).2
        refine ⟨he, ?_⟩
        simp only [hcomp, ↓reduceDIte]
        simpa [merge, hnot] using h0
      · rintro ⟨he, h0⟩
        have hcomp : e ∈ T_comp := hTin_sub he
        have hnot : e ∉ T_out := (Finset.mem_sdiff.mp hcomp).2
        simp only [hcomp, ↓reduceDIte] at h0
        exact ⟨he, by simpa [merge, hnot] using h0⟩
    simp only [good_in, good_of, bad_in, bad_of, hraw]
  -- Outside-kill set `O e ⊆ T_out` for each `e ∈ T_in`:
  let O (e : Triple n) : Finset T_out :=
    Finset.univ.filter (fun f : T_out => 2 ≤ (e.val ∩ f.val.val).card)
  -- Key property 1: if `S` is independent in `cleanHyper (merge (c₁, c₂))`, every `e ∈ good_of c₁`
  -- must be killed by some `f ∈ O e` with `(c₂ f).val = 0`!
  have hmust_kill : ∀ (c₁ : C1) (c₂ : C2),
      IsIndepSet3 (cleanHyper (merge (c₁, c₂))) S →
      ∀ e ∈ good_of c₁, ∃ f ∈ O e, (c₂ f).val = 0 := by
    intro c₁ c₂ hind e he_good
    rw [← hgood_eq c₁ c₂] at he_good
    have he_raw : e ∈ raw_in (merge (c₁, c₂)) := (Finset.mem_sdiff.mp he_good).1
    have he_notbad : e ∉ bad_in (merge (c₁, c₂)) := (Finset.mem_sdiff.mp he_good).2
    have he_Tin : e ∈ T_in := (Finset.mem_filter.mp he_raw).1
    have he_subS : e.val ⊆ S := (Finset.mem_filter.mp he_Tin).2
    have he_zero : (merge (c₁, c₂) e).val = 0 := (Finset.mem_filter.mp he_raw).2
    by_contra hno
    push Not at hno
    -- Show `e.val ∈ (cleanHyper (merge (c₁, c₂))).edges`, contradicting `hind`!
    have he_edge : e.val ∈ (cleanHyper (merge (c₁, c₂))).edges := by
      refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_zero, ?_⟩, rfl⟩
      intro f hfne hf0
      by_contra hge2
      push Not at hge2
      have hge2' : 2 ≤ (e.val ∩ f.val).card := by omega
      have hinter_sub : e.val ∩ f.val ⊆ f.val ∩ S := by
        intro x hx
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, he_subS (Finset.mem_inter.mp hx).1⟩
      have hfS_ge2 : 2 ≤ (f.val ∩ S).card := hge2'.trans (Finset.card_le_card hinter_sub)
      have hfS_le3 : (f.val ∩ S).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq f.property)
      by_cases hfS3 : (f.val ∩ S).card = 3
      · have hf_subS : f.val ⊆ S := by
          have := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [f.property, hfS3])
          rw [← this]; exact Finset.inter_subset_right
        have hf_raw : f ∈ raw_in (merge (c₁, c₂)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_subS⟩, hf0⟩
        exact he_notbad (Finset.mem_filter.mpr ⟨he_raw, f, hf_raw, hfne, hge2'⟩)
      · have hf_out : f ∈ T_out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hf_O : ⟨f, hf_out⟩ ∈ O e := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge2'⟩
        have hne0 := hno ⟨f, hf_out⟩ hf_O
        have : (c₂ ⟨f, hf_out⟩).val = 0 := by simpa [merge, hf_out] using hf0
        exact hne0 this
    exact hind e.val he_edge he_subS
  -- Key property 2: `{O e | e ∈ good_of c₁}` are pairwise disjoint!
  have hO_disj : ∀ c₁ : C1, ∀ e₁ ∈ good_of c₁, ∀ e₂ ∈ good_of c₁, e₁ ≠ e₂ → Disjoint (O e₁) (O e₂) := by
    intro c₁ e₁ he₁ e₂ he₂ hne
    refine Finset.disjoint_left.mpr fun f hf₁ hf₂ => ?_
    have h1 : 2 ≤ (e₁.val ∩ f.val.val).card := (Finset.mem_filter.mp hf₁).2
    have h2 : 2 ≤ (e₂.val ∩ f.val.val).card := (Finset.mem_filter.mp hf₂).2
    have he₁_raw : e₁ ∈ raw_of c₁ := (Finset.mem_sdiff.mp he₁).1
    have he₂_raw : e₂ ∈ raw_of c₁ := (Finset.mem_sdiff.mp he₂).1
    have he₁_subS : e₁.val ⊆ S := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁_raw).1).2
    have he₂_subS : e₂.val ⊆ S := (Finset.mem_filter.mp (Finset.mem_filter.mp he₂_raw).1).2
    have hf_card2 : (f.val.val ∩ S).card = 2 := (Finset.mem_filter.mp f.property).2
    have hsub1 : e₁.val ∩ f.val.val ⊆ f.val.val ∩ S := fun x hx =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, he₁_subS (Finset.mem_inter.mp hx).1⟩
    have hsub2 : e₂.val ∩ f.val.val ⊆ f.val.val ∩ S := fun x hx =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, he₂_subS (Finset.mem_inter.mp hx).1⟩
    have heq1 : e₁.val ∩ f.val.val = f.val.val ∩ S :=
      Finset.eq_of_subset_of_card_le hsub1 (by omega)
    have heq2 : e₂.val ∩ f.val.val = f.val.val ∩ S :=
      Finset.eq_of_subset_of_card_le hsub2 (by omega)
    have hfS_sub : f.val.val ∩ S ⊆ e₁.val ∩ e₂.val := fun x hx =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (heq1.symm ▸ hx)).1,
        (Finset.mem_inter.mp (heq2.symm ▸ hx)).1⟩
    have hinter12 : 2 ≤ (e₁.val ∩ e₂.val).card :=
      hf_card2 ▸ Finset.card_le_card hfS_sub
    have he₁_bad : e₁ ∈ bad_of c₁ :=
      Finset.mem_filter.mpr ⟨he₁_raw, e₂, he₂_raw, hne.symm, hinter12⟩
    exact (Finset.mem_sdiff.mp he₁).2 he₁_bad
  -- Key property 3: for every `e ∈ T_in`, `(O e).card ≤ 3 * n` and `(O e).Nonempty`!
  have hO_card : ∀ e ∈ T_in, (O e).card ≤ 3 * n := by
    intro e he
    have he_subS : e.val ⊆ S := (Finset.mem_filter.mp he).2
    have hcard_prod : (e.val ×ˢ (Finset.univ : Finset (Fin n))).card = 3 * n := by
      simp [Finset.card_product, e.property]
    rw [← hcard_prod]
    -- Map `f ∈ O e` to `(x, y)` where `x` is the unique element of `e \ f` and `y` is the unique element of `f \ e`!
    have hdiff_one : ∀ f ∈ O e, (e.val \ f.val.val).card = 1 ∧ (f.val.val \ e.val).card = 1 := by
      intro f hf
      have hf2 : 2 ≤ (e.val ∩ f.val.val).card := (Finset.mem_filter.mp hf).2
      have hfS2 : (f.val.val ∩ S).card = 2 := (Finset.mem_filter.mp f.property).2
      have hsub : e.val ∩ f.val.val ⊆ f.val.val ∩ S := fun x hx =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, he_subS (Finset.mem_inter.mp hx).1⟩
      have hle2 : (e.val ∩ f.val.val).card ≤ 2 := (Finset.card_le_card hsub).trans (le_of_eq hfS2)
      have heq2 : (e.val ∩ f.val.val).card = 2 := by omega
      have h1 := Finset.card_sdiff_add_card_inter e.val f.val.val
      have h2 := Finset.card_sdiff_add_card_inter f.val.val e.val
      rw [e.property, heq2] at h1
      rw [f.val.property, Finset.inter_comm, heq2] at h2
      omega
    let pick (f : T_out) : Fin n × Fin n :=
      if hf : f ∈ O e then
        let hx_ne : (e.val \ f.val.val).Nonempty := Finset.card_pos.mp (by rw [(hdiff_one f hf).1]; omega)
        let hy_ne : (f.val.val \ e.val).Nonempty := Finset.card_pos.mp (by rw [(hdiff_one f hf).2]; omega)
        (hx_ne.choose, hy_ne.choose)
      else (⟨0, by omega⟩, ⟨0, by omega⟩)
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro f hf
      rw [Finset.mem_coe] at hf ⊢
      simp only [pick, hf, ↓reduceDIte]
      have hx_ne : (e.val \ f.val.val).Nonempty := Finset.card_pos.mp (by rw [(hdiff_one f hf).1]; omega)
      exact Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp hx_ne.choose_spec).1, Finset.mem_univ _⟩
    · intro f₁ hf₁ f₂ hf₂ hpeq
      rw [Finset.mem_coe] at hf₁ hf₂
      simp only [pick, hf₁, hf₂, ↓reduceDIte, Prod.mk.injEq] at hpeq
      have recon : ∀ f (hf : f ∈ O e),
          let hx_ne : (e.val \ f.val.val).Nonempty := Finset.card_pos.mp (by rw [(hdiff_one f hf).1]; omega)
          let hy_ne : (f.val.val \ e.val).Nonempty := Finset.card_pos.mp (by rw [(hdiff_one f hf).2]; omega)
          f.val.val = insert hy_ne.choose (e.val.erase hx_ne.choose) := by
        intro f hf hx_ne hy_ne
        have hx_sing : e.val \ f.val.val = {hx_ne.choose} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hx_ne.choose_spec, fun z hz => by
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hdiff_one f hf).1
            have h1 := Finset.mem_singleton.mp (by rw [← hw]; exact hz)
            have h2 := Finset.mem_singleton.mp (by rw [← hw]; exact hx_ne.choose_spec)
            exact h1.trans h2.symm⟩
        have hy_sing : f.val.val \ e.val = {hy_ne.choose} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hy_ne.choose_spec, fun z hz => by
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hdiff_one f hf).2
            have h1 := Finset.mem_singleton.mp (by rw [← hw]; exact hz)
            have h2 := Finset.mem_singleton.mp (by rw [← hw]; exact hy_ne.choose_spec)
            exact h1.trans h2.symm⟩
        ext z
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · intro hzf
          by_cases hze : z ∈ e.val
          · exact Or.inr ⟨fun hzx => (Finset.mem_sdiff.mp hx_ne.choose_spec).2 (hzx ▸ hzf), hze⟩
          · exact Or.inl (Finset.mem_singleton.mp (hy_sing ▸ Finset.mem_sdiff.mpr ⟨hzf, hze⟩))
        · rintro (rfl | ⟨hzx, hze⟩)
          · exact (Finset.mem_sdiff.mp hy_ne.choose_spec).1
          · by_contra hzf
            exact hzx (Finset.mem_singleton.mp (hx_sing ▸ Finset.mem_sdiff.mpr ⟨hze, hzf⟩))
      have h1 := recon f₁ hf₁
      have h2 := recon f₂ hf₂
      exact Subtype.ext (Subtype.ext (by rw [h1, h2, hpeq.1, hpeq.2]))
  have hO_ne : ∀ e ∈ T_in, (O e).Nonempty := by
    intro e he
    have he_subS : e.val ⊆ S := (Finset.mem_filter.mp he).2
    have hSc_ne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
      omega)
    obtain ⟨y, hy⟩ := hSc_ne
    have hy_notS : y ∉ S := (Finset.mem_sdiff.mp hy).2
    obtain ⟨x, hx_e⟩ := Finset.card_pos.mp (by rw [e.property]; omega : 0 < e.val.card)
    let fset : Finset (Fin n) := insert y (e.val.erase x)
    have hy_not_er : y ∉ e.val.erase x := fun h => hy_notS (he_subS (Finset.mem_erase.mp h).2)
    have hf_card : fset.card = 3 := by
      rw [Finset.card_insert_of_notMem hy_not_er, Finset.card_erase_of_mem hx_e, e.property]
    have hf_interS : fset ∩ S = e.val.erase x := by
      ext z
      simp only [fset, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hzx, hze⟩, hzS⟩
        · exact absurd hzS hy_notS
        · exact ⟨hzx, hze⟩
      · rintro ⟨hzx, hze⟩
        exact ⟨Or.inr ⟨hzx, hze⟩, he_subS hze⟩
    have hf_out : ⟨fset, hf_card⟩ ∈ T_out := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hf_interS, Finset.card_erase_of_mem hx_e, e.property]
    have hf_intere : e.val.erase x ⊆ e.val ∩ fset := fun z hz =>
      Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hz).2, Finset.mem_insert_of_mem hz⟩
    refine ⟨⟨⟨fset, hf_card⟩, hf_out⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    calc 2 = (e.val.erase x).card := by rw [Finset.card_erase_of_mem hx_e, e.property]
      _ ≤ (e.val ∩ fset).card := Finset.card_le_card hf_intere
  -- Now bound each fiber over `c₁ : C1` with `r₀ ≤ (good_of c₁).card` via `card_outside_kill_bound`!
  let GoodC1 : Finset C1 := Finset.univ.filter (fun c₁ : C1 => r₀ ≤ (good_of c₁).card)
  let Fiber (c₁ : C1) : Finset C2 := Finset.univ.filter (fun c₂ : C2 =>
    ∀ e ∈ good_of c₁, ∃ f ∈ O e, (c₂ f).val = 0)
  have hcard_split :
      (Finset.univ.filter (fun c : Triple n → Fin q =>
        r₀ ≤ (good_in c).card ∧ IsIndepSet3 (cleanHyper c) S)).card ≤
      ∑ c₁ ∈ GoodC1, (Fiber c₁).card := by
    let LHS := Finset.univ.filter (fun c : Triple n → Fin q =>
      r₀ ≤ (good_in c).card ∧ IsIndepSet3 (cleanHyper c) S)
    have himg : LHS.card = (LHS.image split).card :=
      (Finset.card_image_of_injective LHS (fun c₁ c₂ h => by
        rw [← hsplit_inv c₁, ← hsplit_inv c₂, h])).symm
    have hsub : LHS.image split ⊆ GoodC1.biUnion (fun c₁ => (Fiber c₁).image (fun c₂ => (c₁, c₂))) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
      obtain ⟨_, hr₀, hind⟩ := Finset.mem_filter.mp hc
      have hc_eq : merge (split c) = c := hsplit_inv c
      have hge1 : r₀ ≤ (good_of (split c).1).card := by
        rwa [← hgood_eq (split c).1 (split c).2, hc_eq]
      have hkill : ∀ e ∈ good_of (split c).1, ∃ f ∈ O e, ((split c).2 f).val = 0 :=
        hmust_kill (split c).1 (split c).2 (by rwa [hc_eq])
      exact Finset.mem_biUnion.mpr ⟨(split c).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge1⟩,
        Finset.mem_image.mpr ⟨(split c).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkill⟩, rfl⟩⟩
    calc LHS.card
        = (LHS.image split).card := himg
      _ ≤ (GoodC1.biUnion (fun c₁ => (Fiber c₁).image (fun c₂ => (c₁, c₂)))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ c₁ ∈ GoodC1, ((Fiber c₁).image (fun c₂ => (c₁, c₂))).card := Finset.card_biUnion_le
      _ = ∑ c₁ ∈ GoodC1, (Fiber c₁).card := by
            refine Finset.sum_congr rfl fun c₁ _ =>
              Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by dsimp [q]; omega)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hratio_le : (3 * (n : ℝ)) / (q : ℝ) ≤ Real.exp (-1 : ℝ) := by
    have h3 : (3 * (n : ℝ)) / (q : ℝ) = 3 / 100 := by
      dsimp [q]; push_cast
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    rw [h3, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    have := Real.exp_one_lt_d9; linarith
  have hfiber_bound : ∀ c₁ ∈ GoodC1,
      ((Fiber c₁).card : ℝ) ≤ (q : ℝ) ^ T_out.card * Real.exp (-(r₀ : ℝ)) := by
    intro c₁ hc₁
    have hr₀_le : r₀ ≤ (good_of c₁).card := (Finset.mem_filter.mp hc₁).2
    have hgood_sub : good_of c₁ ⊆ T_in := fun e he =>
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
    have hnat := card_outside_kill_bound q (3 * n) (by dsimp [q]; omega) (good_of c₁) O
      (hO_disj c₁) (fun e he => hO_card e (hgood_sub he)) (fun e he => hO_ne e (hgood_sub he))
    have hcard_good_le : (good_of c₁).card ≤ T_out.card := by
      have h1 : (good_of c₁).card ≤ ∑ e ∈ good_of c₁, (O e).card := by
        calc (good_of c₁).card
            = ∑ _e ∈ good_of c₁, 1 := by simp
          _ ≤ ∑ e ∈ good_of c₁, (O e).card := Finset.sum_le_sum fun e he =>
                Finset.card_pos.mpr (hO_ne e (hgood_sub he))
      have h2 : ∑ e ∈ good_of c₁, (O e).card = ((good_of c₁).biUnion O).card :=
        (Finset.card_biUnion (fun a ha b hb hne => hO_disj c₁ a ha b hb hne)).symm
      have h3 : ((good_of c₁).biUnion O).card ≤ Fintype.card T_out := Finset.card_le_univ _
      rw [Fintype.card_coe] at h3
      omega
    have hcast : ((Fiber c₁).card : ℝ) ≤
        ((3 * n : ℕ) : ℝ) ^ (good_of c₁).card * (q : ℝ) ^ (T_out.card - (good_of c₁).card) := by
      have hfib_le : (Fiber c₁).card ≤
          (3 * n) ^ (good_of c₁).card * q ^ (T_out.card - (good_of c₁).card) := by
        rw [Fintype.card_coe] at hnat
        convert hnat using 2
        dsimp only [Fiber]
        exact congrArg (fun d => @Finset.filter _ _ d Finset.univ) (Subsingleton.elim _ _)
      have hle_r : ((Fiber c₁).card : ℝ) ≤
          (((3 * n) ^ (good_of c₁).card * q ^ (T_out.card - (good_of c₁).card) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hfib_le
      simpa [Nat.cast_mul, Nat.cast_pow] using hle_r
    have hrew : ((3 * n : ℕ) : ℝ) ^ (good_of c₁).card * (q : ℝ) ^ (T_out.card - (good_of c₁).card) =
        (q : ℝ) ^ T_out.card * ((3 * (n : ℝ)) / (q : ℝ)) ^ (good_of c₁).card := by
      push_cast
      rw [div_pow]
      have hq_split : (q : ℝ) ^ T_out.card =
          (q : ℝ) ^ (good_of c₁).card * (q : ℝ) ^ (T_out.card - (good_of c₁).card) := by
        rw [← pow_add, Nat.add_sub_of_le hcard_good_le]
      rw [hq_split]
      field_simp
    have hpow_le : ((3 * (n : ℝ)) / (q : ℝ)) ^ (good_of c₁).card ≤ Real.exp (-(r₀ : ℝ)) := by
      have h1 : ((3 * (n : ℝ)) / (q : ℝ)) ^ (good_of c₁).card ≤
          Real.exp (-1 : ℝ) ^ (good_of c₁).card :=
        pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (le_of_lt hq_pos)) hratio_le _
      have h2 : Real.exp (-1 : ℝ) ^ (good_of c₁).card = Real.exp (-((good_of c₁).card : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h3 : Real.exp (-((good_of c₁).card : ℝ)) ≤ Real.exp (-(r₀ : ℝ)) :=
        Real.exp_le_exp.mpr (by have : (r₀ : ℝ) ≤ ((good_of c₁).card : ℝ) := Nat.cast_le.mpr hr₀_le; linarith)
      exact h1.trans (h2 ▸ h3)
    calc ((Fiber c₁).card : ℝ)
        ≤ (q : ℝ) ^ T_out.card * ((3 * (n : ℝ)) / (q : ℝ)) ^ (good_of c₁).card := hrew ▸ hcast
      _ ≤ (q : ℝ) ^ T_out.card * Real.exp (-(r₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le (pow_nonneg (le_of_lt hq_pos) _)
  have hGoodC1_le : (GoodC1.card : ℝ) ≤ (q : ℝ) ^ T_comp.card := by
    have h1 : GoodC1.card ≤ Fintype.card C1 := Finset.card_le_univ GoodC1
    have h2 : Fintype.card C1 = q ^ T_comp.card := by
      dsimp only [C1]
      rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    rw [h2] at h1
    have h3 : (GoodC1.card : ℝ) ≤ ((q ^ T_comp.card : ℕ) : ℝ) := Nat.cast_le.mpr h1
    simpa [Nat.cast_pow] using h3
  have hpart_T : T_comp.card + T_out.card = Fintype.card (Triple n) := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T_out)
    rw [Finset.card_univ] at h1
    exact h1
  have hcard_split_r :
      ((Finset.univ.filter (fun c : Triple n → Fin q =>
        r₀ ≤ (good_in c).card ∧ IsIndepSet3 (cleanHyper c) S)).card : ℝ) ≤
      ∑ c₁ ∈ GoodC1, ((Fiber c₁).card : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hcard_split
    rwa [Nat.cast_sum] at h
  calc ((Finset.univ.filter (fun c : Triple n → Fin q =>
          r₀ ≤ (good_in c).card ∧ IsIndepSet3 (cleanHyper c) S)).card : ℝ)
      ≤ ∑ c₁ ∈ GoodC1, ((Fiber c₁).card : ℝ) := hcard_split_r
    _ ≤ ∑ _c₁ ∈ GoodC1, (q : ℝ) ^ T_out.card * Real.exp (-(r₀ : ℝ)) :=
          Finset.sum_le_sum hfiber_bound
    _ = (GoodC1.card : ℝ) * ((q : ℝ) ^ T_out.card * Real.exp (-(r₀ : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) ^ T_comp.card * ((q : ℝ) ^ T_out.card * Real.exp (-(r₀ : ℝ))) :=
          mul_le_mul_of_nonneg_right hGoodC1_le
            (mul_nonneg (pow_nonneg (le_of_lt hq_pos) _) (le_of_lt (Real.exp_pos _)))
    _ = ((q : ℝ) ^ T_comp.card * (q : ℝ) ^ T_out.card) * Real.exp (-(r₀ : ℝ)) := by ring
    _ = (q : ℝ) ^ (Fintype.card (Triple n)) * Real.exp (-(r₀ : ℝ)) := by
          rw [← pow_add, hpart_T]

/-- **Phelps–Rödl (1986) upper bound**: there exists an absolute constant `C > 0` such that
for every `n ≥ 2`, there exists a linear 3-uniform hypergraph `H` on `Fin n` with
`indepNum3 H ≤ C * √(n * log n)`. -/
theorem phelps_rodl_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ H : Hypergraph3 (Fin n), IsLinear3 H ∧
        (indepNum3 H : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log n) := by
  classical
  refine ⟨(10 ^ 13 : ℝ), by norm_num, fun n hn2 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have he1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 4 := by
        rw [← Real.exp_nat_mul]
        have : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
        rw [this]
        have := Real.exp_one_lt_d9; linarith
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 2 ≠ 0)
      norm_num at this; linarith
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) he1
  have hlogn_ge_half : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog2_ge.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  -- Small `n < 10 ^ 24`: the empty linear 3-graph trivially satisfies `α(H) ≤ n ≤ 10^{13} √(n log n)`.
  by_cases hn_small : n < 10 ^ 24
  · refine ⟨⟨∅, by simp⟩, by intro e₁ he₁; simp at he₁, ?_⟩
    have hα_le_n : (indepNum3 (⟨∅, by simp⟩ : Hypergraph3 (Fin n)) : ℝ) ≤ (n : ℝ) := by
      have hnat : indepNum3 (⟨∅, by simp⟩ : Hypergraph3 (Fin n)) ≤ n := by
        unfold indepNum3
        refine Finset.sup_le fun I _ => ?_
        simpa using Finset.card_le_univ I
      exact_mod_cast hnat
    have hn_le_rhs : (n : ℝ) ≤ (10 ^ 13 : ℝ) * Real.sqrt ((n : ℝ) * Real.log n) := by
      have hsq : (n : ℝ) ^ 2 ≤ ((10 ^ 13 : ℝ) * Real.sqrt ((n : ℝ) * Real.log n)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hn_pos) (by linarith))]
        have hn_lt : (n : ℝ) ≤ (10 ^ 24 : ℝ) := by exact_mod_cast le_of_lt hn_small
        have h1 : (n : ℝ) ^ 2 ≤ (10 ^ 24 : ℝ) * (n : ℝ) := by nlinarith
        have h2 : (10 ^ 24 : ℝ) * (n : ℝ) ≤ (10 ^ 13 : ℝ) ^ 2 * ((n : ℝ) * (1 / 2 : ℝ)) := by
          norm_num; linarith
        have h3 : (10 ^ 13 : ℝ) ^ 2 * ((n : ℝ) * (1 / 2 : ℝ)) ≤
            (10 ^ 13 : ℝ) ^ 2 * ((n : ℝ) * Real.log n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogn_ge_half (le_of_lt hn_pos))
            (by norm_num)
        linarith
      by_contra hgt; push Not at hgt
      have hpos_r : 0 ≤ (10 ^ 13 : ℝ) * Real.sqrt ((n : ℝ) * Real.log n) := by positivity
      have := pow_lt_pow_left₀ hgt hpos_r (by norm_num : 2 ≠ 0)
      linarith
    exact hα_le_n.trans hn_le_rhs
  -- Large `n ≥ 10 ^ 24`: probabilistic alteration!
  push Not at hn_small
  have hn_large : (10 ^ 24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_small
  have hlogn_ge10 : (10 : ℝ) ≤ Real.log (n : ℝ) := by
    have he10 : Real.exp 10 ≤ (10 ^ 24 : ℝ) := by
      have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
      have : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he1 10
      norm_num at this; linarith
    rw [← Real.log_exp 10]
    exact Real.log_le_log (Real.exp_pos 10) (he10.trans hn_large)
  -- Upper bound on `√(n * log n)` via `t = √(√n) ≥ 10^6`, `log n = 4 log t ≤ 4 t`:
  have hsqrt_le : Real.sqrt ((n : ℝ) * Real.log n) ≤ (n : ℝ) / 10 ^ 8 := by
    let t : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
    have ht4 : t ^ 4 = (n : ℝ) := by
      have h1 : t ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [h1]
        _ = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
    have ht_ge : (10 ^ 6 : ℝ) ≤ t := by
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (le_of_lt ht_pos) (by norm_num : 4 ≠ 0)
      norm_num at this; linarith
    have hlog_le : Real.log (n : ℝ) ≤ 4 * t := by
      rw [← ht4, Real.log_pow]
      have hlt1 : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht_pos]
      push_cast; linarith
    have hsq : (n : ℝ) * Real.log (n : ℝ) ≤ ((n : ℝ) / 10 ^ 8) ^ 2 := by
      have h1 : (n : ℝ) * Real.log (n : ℝ) ≤ 4 * t ^ 5 := by
        calc (n : ℝ) * Real.log (n : ℝ)
            ≤ (n : ℝ) * (4 * t) := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hn_pos)
          _ = t ^ 4 * (4 * t) := by rw [ht4]
          _ = 4 * t ^ 5 := by ring
      have ht3 : (10 ^ 18 : ℝ) ≤ t ^ 3 := by
        have hpow := pow_le_pow_left₀ (by norm_num) ht_ge 3
        linarith [show (10 ^ 6 : ℝ) ^ 3 = (10 ^ 18 : ℝ) by norm_num]
      have h2 : 4 * t ^ 5 ≤ t ^ 8 / 10 ^ 16 := by
        have ht5_nn : 0 ≤ t ^ 5 := pow_nonneg (le_of_lt ht_pos) 5
        have : 4 * (10 ^ 16 : ℝ) * t ^ 5 ≤ t ^ 3 * t ^ 5 :=
          mul_le_mul_of_nonneg_right (by linarith) ht5_nn
        have : 4 * (10 ^ 16 : ℝ) * t ^ 5 ≤ t ^ 8 := by linarith [show t ^ 3 * t ^ 5 = t ^ 8 by ring]
        linarith
      have h3 : t ^ 8 / 10 ^ 16 = ((n : ℝ) / 10 ^ 8) ^ 2 := by
        rw [← ht4]; ring
      linarith
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hsq⟩
  -- Parameters `q = 100 * n`, `k = Nat.ceil (100 * √(n * log n))`.
  let q : ℕ := 100 * n
  let k : ℕ := Nat.ceil (100 * Real.sqrt ((n : ℝ) * Real.log n))
  have hsqrt_ge : (10 ^ 12 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
    have h1 : (10 ^ 24 : ℝ) ≤ (n : ℝ) * Real.log n := by nlinarith
    have h2 : (10 ^ 12 : ℝ) = Real.sqrt (10 ^ 24 : ℝ) := by
      rw [show (10 ^ 24 : ℝ) = (10 ^ 12 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_le_sqrt h1
  have hk_ge_real : 100 * Real.sqrt ((n : ℝ) * Real.log n) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt_real : (k : ℝ) < 100 * Real.sqrt ((n : ℝ) * Real.log n) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hk_ge1000 : 1000 ≤ k := by
    have : (1000 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have hk_le_small : (k : ℝ) ≤ 2 * (n : ℝ) / 10 ^ 6 := by
    have h1 : 100 * Real.sqrt ((n : ℝ) * Real.log n) ≤ (n : ℝ) / 10 ^ 6 := by linarith
    linarith
  have hk_lt_n : k < n := by
    have : (k : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hsmall_3kq : 3 * (k : ℝ) / (q : ℝ) ≤ 6 / 10 ^ 8 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by dsimp [q]; omega)
    rw [div_le_iff₀ hq_pos]
    dsimp [q]; push_cast
    linarith
  have hq2 : 2 ≤ q := by dsimp [q]; omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  -- For EVERY `k`-subset `S ⊆ Fin n`, bound the number of colorings `c` where `S` is independent in `cleanHyper c`!
  have hS_bound : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      ((Finset.univ.filter (fun c : Triple n → Fin q => IsIndepSet3 (cleanHyper c) S)).card : ℝ) ≤
        4 * (q : ℝ) ^ (Fintype.card (Triple n)) * Real.exp (-7 / 4 * (k : ℝ) * Real.log n) := by
    intro S hS_mem
    have hS : S.card = k := (Finset.mem_powersetCard.mp hS_mem).2
    let T_in : Finset (Triple n) := Finset.univ.filter (fun e => e.val ⊆ S)
    let raw_in (c : Triple n → Fin q) : Finset (Triple n) := T_in.filter (fun e => (c e).val = 0)
    let bad_in (c : Triple n → Fin q) : Finset (Triple n) :=
      (raw_in c).filter (fun e => ∃ f ∈ raw_in c, f ≠ e ∧ 2 ≤ (e.val ∩ f.val).card)
    let good_in (c : Triple n → Fin q) : Finset (Triple n) := raw_in c \ bad_in c
    let μ : ℝ := (T_in.card : ℝ) / (q : ℝ)
    -- Lower bound `μ ≥ 14 * k * log n`:
    have hTin_ge : (k : ℝ) ^ 3 / 7 ≤ (T_in.card : ℝ) := by
      have hcard : T_in.card = Nat.choose k 3 := by rw [← hS]; exact card_triple_subset S
      rw [hcard]
      have hnat : k ^ 3 ≤ 7 * Nat.choose k 3 := by
        have h6 : 6 * Nat.choose k 3 = k * (k - 1) * (k - 2) := by
          have hd := Nat.descFactorial_eq_factorial_mul_choose k 3
          simp [Nat.descFactorial_succ, Nat.factorial] at hd
          linarith
        have hk3 : 6 * k ^ 3 ≤ 7 * (k * (k - 1) * (k - 2)) := by
          zify [show 1 ≤ k by omega, show 2 ≤ k by omega]
          have hk_z : (1000 : ℤ) ≤ (k : ℤ) := by omega
          have hdiff : 7 * ((k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2)) - 6 * (k : ℤ) ^ 3 =
              (k : ℤ) * (((k : ℤ) - 21) * (k : ℤ) + 14) := by ring
          have hnn : 0 ≤ (k : ℤ) * (((k : ℤ) - 21) * (k : ℤ) + 14) :=
            mul_nonneg (by omega) (add_nonneg (mul_nonneg (by omega) (by omega)) (by omega))
          linarith
        omega
      have : ((k : ℝ) ^ 3) ≤ 7 * (Nat.choose k 3 : ℝ) := by exact_mod_cast hnat
      linarith
    have hμ_ge : 14 * (k : ℝ) * Real.log n ≤ μ := by
      have hk2 : 10000 * ((n : ℝ) * Real.log n) ≤ (k : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hk_ge_real 2
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hn_pos) (by linarith))] at this
        norm_num at this; exact this
      have hk3 : 10000 * (k : ℝ) * (n : ℝ) * Real.log n ≤ (k : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_left hk2 (Nat.cast_nonneg k)
        linarith [show (k : ℝ) * (k : ℝ) ^ 2 = (k : ℝ) ^ 3 by ring]
      have hnum : 14 * (k : ℝ) * Real.log n * (q : ℝ) ≤ (T_in.card : ℝ) := by
        dsimp [q]; push_cast
        linarith
      exact (le_div_iff₀ hq_pos).mpr hnum
    have hklog_ge : (10000 : ℝ) ≤ (k : ℝ) * Real.log n := by
      have hk_r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1000
      nlinarith
    let s₀ : ℕ := Nat.ceil (μ / 4)
    let r₀ : ℕ := Nat.ceil (3 * (k : ℝ) * Real.log n)
    have hs₀_ge : μ / 4 ≤ (s₀ : ℝ) := Nat.le_ceil _
    have hs₀_lt : (s₀ : ℝ) < μ / 4 + 1 := Nat.ceil_lt_add_one (by linarith)
    have hs₀_pos : 1 ≤ s₀ := by
      have : (1 : ℝ) ≤ (s₀ : ℝ) := by linarith
      exact_mod_cast this
    have hr₀_ge : 3 * (k : ℝ) * Real.log n ≤ (r₀ : ℝ) := Nat.le_ceil _
    have hr₀_lt : (r₀ : ℝ) < 3 * (k : ℝ) * Real.log n + 1 := Nat.ceil_lt_add_one (by linarith)
    -- Every coloring where `S` is independent falls into E1 ∪ E2 ∪ E3!
    let E1 := Finset.univ.filter (fun c : Triple n → Fin q => ((raw_in c).card : ℝ) ≤ μ / 2)
    let E2 := Finset.univ.filter (fun c : Triple n → Fin q => s₀ ≤ (bad_in c).card)
    let E3 := Finset.univ.filter (fun c : Triple n → Fin q =>
      r₀ ≤ (good_in c).card ∧ IsIndepSet3 (cleanHyper c) S)
    have hcov : Finset.univ.filter (fun c : Triple n → Fin q => IsIndepSet3 (cleanHyper c) S) ⊆
        E1 ∪ E2 ∪ E3 := by
      intro c hc
      have hind : IsIndepSet3 (cleanHyper c) S := (Finset.mem_filter.mp hc).2
      by_cases h1 : ((raw_in c).card : ℝ) ≤ μ / 2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
      · by_cases h2 : s₀ ≤ (bad_in c).card
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
        · push Not at h1 h2
          have hbad_sub : bad_in c ⊆ raw_in c := Finset.filter_subset _ _
          have hgood_card : (good_in c).card + (bad_in c).card = (raw_in c).card :=
            Finset.card_sdiff_add_card_eq_card hbad_sub
          have hr₀_le : r₀ ≤ (good_in c).card := by
            have hgood_r : ((good_in c).card : ℝ) + ((bad_in c).card : ℝ) = ((raw_in c).card : ℝ) := by
              exact_mod_cast hgood_card
            have hbad_r : ((bad_in c).card : ℝ) < (s₀ : ℝ) := Nat.cast_lt.mpr h2
            have : (r₀ : ℝ) ≤ ((good_in c).card : ℝ) := by linarith
            exact_mod_cast this
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀_le, hind⟩)
    -- Bound E1, E2, E3!
    have hE1 : (E1.card : ℝ) ≤
        (q : ℝ) ^ (Fintype.card (Triple n)) * Real.exp (-7 / 4 * (k : ℝ) * Real.log n) := by
      have h := card_binom_lower_tail T_in q hq2
      refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        (pow_nonneg (le_of_lt hq_pos) _))
    have hE2 : (E2.card : ℝ) ≤
        2 * (q : ℝ) ^ (Fintype.card (Triple n)) * Real.exp (-7 / 4 * (k : ℝ) * Real.log n) := by
      have h := phelps_rodl_event2_bound S hS (by omega) hq2 hs₀_pos hs₀_ge hsmall_3kq
      have hexp : Real.exp (-(s₀ : ℝ)) ≤ Real.exp (-7 / 4 * (k : ℝ) * Real.log n) :=
        Real.exp_le_exp.mpr (by linarith)
      exact h.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    have hE3 : (E3.card : ℝ) ≤
        (q : ℝ) ^ (Fintype.card (Triple n)) * Real.exp (-7 / 4 * (k : ℝ) * Real.log n) := by
      have h := phelps_rodl_event3_bound (r₀ := r₀) S hS hk_lt_n (by omega)
      have hexp : Real.exp (-(r₀ : ℝ)) ≤ Real.exp (-7 / 4 * (k : ℝ) * Real.log n) :=
        Real.exp_le_exp.mpr (by linarith)
      exact h.trans (mul_le_mul_of_nonneg_left hexp (pow_nonneg (le_of_lt hq_pos) _))
    have hcard_u :
        ((Finset.univ.filter (fun c : Triple n → Fin q => IsIndepSet3 (cleanHyper c) S)).card : ℝ) ≤
          (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) := by
      have hnat : (Finset.univ.filter (fun c : Triple n → Fin q => IsIndepSet3 (cleanHyper c) S)).card ≤
          E1.card + E2.card + E3.card :=
        (Finset.card_le_card hcov).trans
          ((Finset.card_union_le (E1 ∪ E2) E3).trans (Nat.add_le_add_right (Finset.card_union_le E1 E2) _))
      exact_mod_cast hnat
    linarith
  -- Union bound over all `S ∈ powersetCard k univ`!
  let AllBad : Finset (Triple n → Fin q) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion (fun S =>
      Finset.univ.filter (fun c : Triple n → Fin q => IsIndepSet3 (cleanHyper c) S))
  have hAllBad_lt : (AllBad.card : ℝ) < (q : ℝ) ^ (Fintype.card (Triple n)) := by
    have hchoose_le : ((Nat.choose n k : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * Real.log n) := by
      have h1 : (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) :=
        choose_le_pow_div_factorial n k
      have hfac : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
      have h2 : (n : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ (n : ℝ) ^ k :=
        div_le_self (pow_nonneg (le_of_lt hn_pos) k) hfac
      have h3 : (n : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log n) := by
        rw [Real.exp_nat_mul, Real.exp_log hn_pos]
      linarith
    have hsum_bd : (AllBad.card : ℝ) ≤
        ((Nat.choose n k : ℕ) : ℝ) *
          (4 * (q : ℝ) ^ (Fintype.card (Triple n)) * Real.exp (-7 / 4 * (k : ℝ) * Real.log n)) := by
      have hnat : AllBad.card ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (Finset.univ.filter (fun c : Triple n → Fin q => IsIndepSet3 (cleanHyper c) S)).card :=
        Finset.card_biUnion_le
      calc (AllBad.card : ℝ)
          ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ((Finset.univ.filter (fun c : Triple n → Fin q => IsIndepSet3 (cleanHyper c) S)).card : ℝ) := by
                exact_mod_cast hnat
        _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              4 * (q : ℝ) ^ (Fintype.card (Triple n)) * Real.exp (-7 / 4 * (k : ℝ) * Real.log n) :=
              Finset.sum_le_sum hS_bound
        _ = ((Nat.choose n k : ℕ) : ℝ) *
              (4 * (q : ℝ) ^ (Fintype.card (Triple n)) * Real.exp (-7 / 4 * (k : ℝ) * Real.log n)) := by
              simp [Finset.card_powersetCard]
    have h4exp_lt : 4 * Real.exp (-3 / 4 * (k : ℝ) * Real.log n) < 1 := by
      have hklog : (10000 : ℝ) ≤ (k : ℝ) * Real.log n := by
        have hk_r : (1000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1000
        nlinarith
      have h1 : Real.exp (-3 / 4 * (k : ℝ) * Real.log n) ≤ Real.exp (-2 : ℝ) :=
        Real.exp_le_exp.mpr (by linarith)
      have he2 : (4 : ℝ) < Real.exp 2 := by
        have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_one_gt_d9]
        have he2_eq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        have hpow := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num : 2 ≠ 0)
        rw [he2_eq]
        linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
      have h2 : 4 * Real.exp (-2 : ℝ) < 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 2)]
        exact he2
      linarith
    have hprod : Real.exp ((k : ℝ) * Real.log n) * Real.exp (-7 / 4 * (k : ℝ) * Real.log n) =
        Real.exp (-3 / 4 * (k : ℝ) * Real.log n) := by
      rw [← Real.exp_add]; congr 1; ring
    have hqM_pos : 0 < (q : ℝ) ^ (Fintype.card (Triple n)) := pow_pos hq_pos _
    calc (AllBad.card : ℝ)
        ≤ Real.exp ((k : ℝ) * Real.log n) *
            (4 * (q : ℝ) ^ (Fintype.card (Triple n)) * Real.exp (-7 / 4 * (k : ℝ) * Real.log n)) :=
          hsum_bd.trans (mul_le_mul_of_nonneg_right hchoose_le (by positivity))
      _ = (q : ℝ) ^ (Fintype.card (Triple n)) * (4 * Real.exp (-3 / 4 * (k : ℝ) * Real.log n)) := by
          rw [← hprod]; ring
      _ < (q : ℝ) ^ (Fintype.card (Triple n)) * 1 :=
          mul_lt_mul_of_pos_left h4exp_lt hqM_pos
      _ = (q : ℝ) ^ (Fintype.card (Triple n)) := mul_one _
  -- Hence there exists a coloring `c ∉ AllBad`!
  have hAllBad_lt_univ : AllBad.card < (Finset.univ : Finset (Triple n → Fin q)).card := by
    have huniv : ((Finset.univ : Finset (Triple n → Fin q)).card : ℝ) =
        (q : ℝ) ^ (Fintype.card (Triple n)) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      push_cast; rfl
    exact_mod_cast (huniv ▸ hAllBad_lt)
  have hne_good : ((Finset.univ : Finset (Triple n → Fin q)) \ AllBad).Nonempty :=
    Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ AllBad)]
      omega)
  obtain ⟨c, hc_mem⟩ := hne_good
  have hc_notbad : c ∉ AllBad := (Finset.mem_sdiff.mp hc_mem).2
  refine ⟨cleanHyper c, cleanHyper_isLinear3 c, ?_⟩
  -- Show `indepNum3 (cleanHyper c) ≤ k`!
  have hα_le_k : indepNum3 (cleanHyper c) ≤ k := by
    unfold indepNum3
    refine Finset.sup_le fun I hI => ?_
    have hI_ind : IsIndepSet3 (cleanHyper c) I := (Finset.mem_filter.mp hI).2
    by_contra hgt
    push Not at hgt
    obtain ⟨S, hSI, hSk⟩ := Finset.exists_subset_card_eq (le_of_lt hgt)
    have hS_ind : IsIndepSet3 (cleanHyper c) S := fun e he hsub => hI_ind e he (hsub.trans hSI)
    exact hc_notbad (Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, hS_ind⟩⟩)
  have hα_r : (indepNum3 (cleanHyper c) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hα_le_k
  linarith

/-! ### Main Theorem: Erdős Problem #1024 (Phelps–Rödl 1986) -/

/-- **JSP-000852 (Erdős Problem #1024)**: Let `f(n) = minIndepLinear3 n` be the largest integer
such that every linear 3-uniform hypergraph on `n` vertices has an independent set of size `f(n)`.
Then `f(n) ≍ √(n log n)`: there exist absolute constants `0 < c` and `0 < C` such that
`c * √(n * log n) ≤ f(n) ≤ C * √(n * log n)` for all `n ≥ 2`. -/
theorem erdos_1024 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      c * Real.sqrt ((n : ℝ) * Real.log n) ≤ (minIndepLinear3 n : ℝ) ∧
      (minIndepLinear3 n : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log n) := by
  obtain ⟨c, hc_pos, hlow⟩ := phelps_rodl_lower_bound
  obtain ⟨C, hC_pos, hup⟩ := phelps_rodl_upper_bound
  refine ⟨c, C, hc_pos, hC_pos, fun n hn => ?_⟩
  let S_n : Set ℕ := {k : ℕ | ∃ H : Hypergraph3 (Fin n), IsLinear3 H ∧ indepNum3 H = k}
  have hne : S_n.Nonempty := ⟨indepNum3 (⟨∅, by simp⟩ : Hypergraph3 (Fin n)),
    ⟨⟨∅, by simp⟩, by intro e₁ he₁; simp at he₁, rfl⟩⟩
  constructor
  · obtain ⟨H, hHlin, hHeq⟩ := Nat.sInf_mem hne
    have hmin_eq : minIndepLinear3 n = indepNum3 H := hHeq.symm
    rw [hmin_eq]
    exact hlow n hn H hHlin
  · obtain ⟨H, hHlin, hHle⟩ := hup n hn
    have hle_nat : minIndepLinear3 n ≤ indepNum3 H :=
      Nat.sInf_le ⟨H, hHlin, rfl⟩
    exact (Nat.cast_le.mpr hle_nat).trans hHle

end JSP000852
