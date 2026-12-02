import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# JSP-000788 (Erdős Problem #948) — Negative Answer to the Erdős–Galvin Subset-Sum Colouring Question

## Original Problem
([Er77c, p. 57], [ErGa91, p. 268], https://www.erdosproblems.com/948):
Is there a function `f(n)` and an integer `k` such that in any `k`-colouring of the positive
integers there exists a strictly increasing sequence `a₁ < a₂ < ⋯` with `aₙ < f(n)` for
infinitely many `n` whose set of finite nonempty subset sums `{∑_{i ∈ S} aᵢ : S finite, nonempty}`
omits at least one colour?

## Result Formalized
The answer is **No**: in fact, for every function `f : ℕ → ℕ`, there exists a colouring
`c : ℕ → ℕ` by infinitely many colours (and hence, for every `k > 0`, a `k`-colouring
`c_k : ℕ → Fin k`) such that for every strictly increasing sequence `a : ℕ → ℕ` with `a n < f n`
for infinitely many `n`, the set of finite nonempty subset sums of `a` attains **every** colour.

## Proof Method
Clean-room formalization of the greedy binary-interval cover colouring (following the
pigeonhole-principle construction of Price/GPT-Pro as exposited by T. F. Bloom).
-/

namespace JSP000788

/-- Cumulative maximum of `f` on `[0, n]`. -/
def cumMax (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n + 1 => max (cumMax f n) (f (n + 1))

lemma cumMax_mono (f : ℕ → ℕ) : Monotone (cumMax f) := by
  refine monotone_nat_of_le_succ fun n => ?_
  exact le_max_left _ _

lemma le_cumMax (f : ℕ → ℕ) {i n : ℕ} (hi : i ≤ n) : f i ≤ cumMax f n := by
  induction hi with
  | refl =>
    cases i with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  | @step m _ ih =>
    exact ih.trans (le_max_left _ _)

/-- Growth envelope `G f k` ensuring that any block sum of `≤ 2^k` terms bounded by
    `cumMax f (2^(k+2))` is strictly below `2 ^ (G f k + 1)`. -/
def G (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  max k (Nat.log 2 (2 ^ (k + 2) * (cumMax f (2 ^ (k + 2)) + 1)) + 1)

lemma le_G (f : ℕ → ℕ) (k : ℕ) : k ≤ G f k :=
  le_max_left _ _

lemma G_mono (f : ℕ → ℕ) : Monotone (G f) := by
  intro a b hab
  unfold G
  apply max_le_max hab
  apply Nat.add_le_add_right
  apply Nat.log_mono_right
  apply Nat.mul_le_mul
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · exact Nat.add_le_add_right (cumMax_mono f (Nat.pow_le_pow_right (by norm_num) (by omega))) 1

lemma bound_lt_two_pow_G (f : ℕ → ℕ) (k : ℕ) :
    2 ^ (k + 2) * (cumMax f (2 ^ (k + 2)) + 1) < 2 ^ (G f k + 1) := by
  have h1 : 2 ^ (k + 2) * (cumMax f (2 ^ (k + 2)) + 1) <
      2 ^ (Nat.log 2 (2 ^ (k + 2) * (cumMax f (2 ^ (k + 2)) + 1)) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
  have h2 : Nat.log 2 (2 ^ (k + 2) * (cumMax f (2 ^ (k + 2)) + 1)) + 1 ≤ G f k + 1 := by
    unfold G
    omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)

/-- 2-adic valuation of a natural number (index of lowest nonzero binary digit for `n > 0`). -/
def v2 (n : ℕ) : ℕ :=
  n.factorization 2

lemma two_pow_v2_dvd (n : ℕ) : 2 ^ v2 n ∣ n :=
  Nat.ordProj_dvd n 2

lemma not_two_pow_succ_v2_dvd {n : ℕ} (hn : n ≠ 0) : ¬ 2 ^ (v2 n + 1) ∣ n :=
  Nat.pow_succ_factorization_not_dvd hn Nat.prime_two

lemma le_v2_of_two_pow_dvd {n k : ℕ} (hn : n ≠ 0) (hdvd : 2 ^ k ∣ n) : k ≤ v2 n := by
  by_contra hlt
  push Not at hlt
  have hsucc : v2 n + 1 ≤ k := hlt
  have h1 : 2 ^ (v2 n + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hsucc
  exact not_two_pow_succ_v2_dvd hn (dvd_trans h1 hdvd)

lemma v2_add_of_dvd {m r M : ℕ} (hm : m ≠ 0) (hle : v2 m ≤ M) (hr : 2 ^ (M + 1) ∣ r) :
    v2 (m + r) = v2 m := by
  have hmr : m + r ≠ 0 := by omega
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hsucc : v2 m + 1 ≤ v2 (m + r) := hlt
    have h1 : 2 ^ (v2 m + 1) ∣ m + r :=
      dvd_trans (Nat.pow_dvd_pow 2 hsucc) (two_pow_v2_dvd (m + r))
    have h2 : 2 ^ (v2 m + 1) ∣ r :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hr
    have h3 : 2 ^ (v2 m + 1) ∣ m := (Nat.dvd_add_left h2).mp h1
    exact not_two_pow_succ_v2_dvd hm h3
  · apply le_v2_of_two_pow_dvd hmr
    have h1 : 2 ^ v2 m ∣ m := two_pow_v2_dvd m
    have h2 : 2 ^ v2 m ∣ r := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hr
    exact dvd_add h1 h2

lemma mod_two_pow_pos_of_v2_le {x M : ℕ} (hx : x ≠ 0) (hle : v2 x ≤ M) :
    0 < x % 2 ^ (M + 1) := by
  by_contra h
  have h0 : x % 2 ^ (M + 1) = 0 := by omega
  have hdvd : 2 ^ (M + 1) ∣ x := Nat.dvd_of_mod_eq_zero h0
  have hsucc : 2 ^ (v2 x + 1) ∣ x := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hdvd
  exact not_two_pow_succ_v2_dvd hx hsucc

/-- Greedy count of intervals `[k, g k]` needed to cover all nonzero binary digits of `x`. -/
def greedyCover (g : ℕ → ℕ) (hg : ∀ k, k ≤ g k) (x : ℕ) : ℕ :=
  if hx : x = 0 then 0
  else
    let r := x % 2 ^ (g (v2 x) + 1)
    1 + greedyCover g hg (x - r)
termination_by x
decreasing_by
  have hpos : 0 < x % 2 ^ (g (v2 x) + 1) := mod_two_pow_pos_of_v2_le hx (hg (v2 x))
  have hle : x % 2 ^ (g (v2 x) + 1) ≤ x := Nat.mod_le x _
  omega

lemma greedyCover_zero (g : ℕ → ℕ) (hg : ∀ k, k ≤ g k) :
    greedyCover g hg 0 = 0 := by
  rw [greedyCover]
  simp

/-- Disjoint block additivity: prepending a low block `m` supported in `[v2 m, g (v2 m)]`
    to a high multiple `rest` of `2 ^ (g (v2 m) + 1)` increases `greedyCover` by exactly `1`. -/
lemma greedyCover_add_block (g : ℕ → ℕ) (hg : ∀ k, k ≤ g k)
    {m rest : ℕ} (hm_pos : 0 < m) (hm_lt : m < 2 ^ (g (v2 m) + 1))
    (hrest : 2 ^ (g (v2 m) + 1) ∣ rest) :
    greedyCover g hg (m + rest) = 1 + greedyCover g hg rest := by
  have hne : m + rest ≠ 0 := by omega
  have hm_ne : m ≠ 0 := by omega
  have hv : v2 (m + rest) = v2 m := v2_add_of_dvd hm_ne (hg (v2 m)) hrest
  rw [greedyCover]
  simp only [hne, ↓reduceDIte, hv]
  rcases hrest with ⟨q, rfl⟩
  have hmod : (m + 2 ^ (g (v2 m) + 1) * q) % 2 ^ (g (v2 m) + 1) = m := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm_lt]
  rw [hmod, Nat.add_sub_cancel_left]

/-- Pigeonhole block extraction: for any strictly increasing sequence `a` hitting `< f n`
    infinitely often, any lower index cutoff `L ≥ 1` and any bit threshold `B`, there exists a
    finite nonempty interval `I` of indices `≥ L` whose sum `m` satisfies `B < v2 m` and
    `m < 2 ^ (G f (v2 m) + 1)`. -/
lemma exists_block_interval (f : ℕ → ℕ) (a : ℕ → ℕ)
    (ha : StrictMono a) (hinf : ∀ N, ∃ n ≥ N, a n < f n)
    (L B : ℕ) (hL : 1 ≤ L) :
    ∃ (I : Finset ℕ) (U : ℕ),
      I.Nonempty ∧
      (∀ i ∈ I, L ≤ i ∧ i < U) ∧
      0 < ∑ i ∈ I, a i ∧
      B < v2 (∑ i ∈ I, a i) ∧
      ∑ i ∈ I, a i < 2 ^ (G f (v2 (∑ i ∈ I, a i)) + 1) := by
  obtain ⟨n, hn_ge, hfn⟩ := hinf (max (2 * L) (L + 2 ^ (B + 1)))
  have hn_2L : 2 * L ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn_B : L + 2 ^ (B + 1) ≤ n := le_trans (le_max_right _ _) hn_ge
  set m := n - L
  have hm_ge : 2 ^ (B + 1) ≤ m := by omega
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_ge
  have hn_le_2m : n ≤ 2 * m := by omega
  set k := Nat.log 2 m
  have hk_ge : B + 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) hm_ge
  have hpow_le_m : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hm_lt_pow : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hn_lt_pow : n < 2 ^ (k + 2) := by
    calc n ≤ 2 * m := hn_le_2m
      _ < 2 * 2 ^ (k + 1) := by omega
      _ = 2 ^ (k + 2) := by rw [Nat.mul_comm, ← Nat.pow_succ]
  -- Pigeonhole on the `2^k + 1` prefix sums modulo `2^k`.
  let pref : ℕ → ℕ := fun t => ∑ i ∈ Finset.Ico L (L + t), a i
  let residue : Fin (2 ^ k + 1) → Fin (2 ^ k) :=
    fun t => ⟨pref t.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
  have hcard : Fintype.card (Fin (2 ^ k)) < Fintype.card (Fin (2 ^ k + 1)) := by
    simp
  obtain ⟨t₁, t₂, hne_t, heq_res⟩ := Fintype.exists_ne_map_eq_of_card_lt residue hcard
  have hmod_eq : pref t₁.val % 2 ^ k = pref t₂.val % 2 ^ k := by
    simpa [residue] using congrArg Fin.val heq_res
  -- Order `s < t`.
  obtain ⟨s, t, hst, ht_le, hst_mod⟩ :
      ∃ s t : ℕ, s < t ∧ t ≤ 2 ^ k ∧ pref s % 2 ^ k = pref t % 2 ^ k := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_t) with hlt | hgt
    · exact ⟨t₁.val, t₂.val, hlt, Nat.le_of_lt_succ t₂.isLt, hmod_eq⟩
    · exact ⟨t₂.val, t₁.val, hgt, Nat.le_of_lt_succ t₁.isLt, hmod_eq.symm⟩
  let I : Finset ℕ := Finset.Ico (L + s) (L + t)
  have hI_nonempty : I.Nonempty := ⟨L + s, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hI_bounds : ∀ i ∈ I, L ≤ i ∧ i < n := by
    intro i hi
    rcases Finset.mem_Ico.mp hi with ⟨hi1, hi2⟩
    exact ⟨by omega, by omega⟩
  -- Split `pref t = pref s + ∑ i ∈ I, a i`.
  have hsplit : pref s + ∑ i ∈ I, a i = pref t := by
    dsimp only [pref, I]
    have hdisj : Disjoint (Finset.Ico L (L + s)) (Finset.Ico (L + s) (L + t)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_Ico] at hi1 hi2
      omega
    rw [← Finset.sum_union hdisj, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  -- Divisibility by `2^k`.
  have hdvd : 2 ^ k ∣ ∑ i ∈ I, a i := by
    refine ⟨pref t / 2 ^ k - pref s / 2 ^ k, ?_⟩
    have h1 := Nat.div_add_mod (pref s) (2 ^ k)
    have h2 := Nat.div_add_mod (pref t) (2 ^ k)
    have hq : pref s / 2 ^ k ≤ pref t / 2 ^ k := Nat.div_le_div_right (by omega)
    rw [Nat.mul_sub_left_distrib]
    omega
  -- Positivity of the block sum (since `L + s ≥ 1` and `a` is strictly increasing).
  have hsum_pos : 0 < ∑ i ∈ I, a i := by
    have hmem : L + s ∈ I := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hge1 : 1 ≤ a (L + s) := by
      have h0 : a 0 < a (L + s) := ha (by omega)
      omega
    exact lt_of_lt_of_le (by omega) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
  have hv2_ge : k ≤ v2 (∑ i ∈ I, a i) := le_v2_of_two_pow_dvd (by omega) hdvd
  have hv2_gt_B : B < v2 (∑ i ∈ I, a i) := by omega
  -- Upper bound on the block sum.
  have hsum_lt : ∑ i ∈ I, a i < 2 ^ (G f (v2 (∑ i ∈ I, a i)) + 1) := by
    have hterm : ∀ i ∈ I, a i ≤ cumMax f (2 ^ (k + 2)) := by
      intro i hi
      have hin : i < n := (hI_bounds i hi).2
      have h1 : a i < a n := ha hin
      have h2 : f n ≤ cumMax f (2 ^ (k + 2)) := le_cumMax f (le_of_lt hn_lt_pow)
      omega
    have hcard_I : I.card ≤ 2 ^ (k + 2) := by
      have hc : I.card = t - s := by
        simp [I, Nat.card_Ico]
        omega
      have h2k : 2 ^ k ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hle1 : ∑ i ∈ I, a i ≤ I.card * cumMax f (2 ^ (k + 2)) := by
      simpa [smul_eq_mul] using Finset.sum_le_card_nsmul I a (cumMax f (2 ^ (k + 2))) hterm
    have hle2 : I.card * cumMax f (2 ^ (k + 2)) ≤
        2 ^ (k + 2) * (cumMax f (2 ^ (k + 2)) + 1) := by
      apply Nat.mul_le_mul hcard_I (Nat.le_succ _)
    have hlt3 : 2 ^ (k + 2) * (cumMax f (2 ^ (k + 2)) + 1) < 2 ^ (G f k + 1) :=
      bound_lt_two_pow_G f k
    have hle4 : 2 ^ (G f k + 1) ≤ 2 ^ (G f (v2 (∑ i ∈ I, a i)) + 1) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right (G_mono f hv2_ge) 1)
    exact lt_of_le_of_lt (le_trans hle1 hle2) (lt_of_lt_of_le hlt3 hle4)
  exact ⟨I, n, hI_nonempty, hI_bounds, hsum_pos, hv2_gt_B, hsum_lt⟩

/-- By chaining `r` disjoint blocks with strictly increasing binary support intervals,
    every cover count `r : ℕ` is attained as a finite subset sum of `a`. -/
lemma exists_finset_greedyCover_eq (f : ℕ → ℕ) (a : ℕ → ℕ)
    (ha : StrictMono a) (hinf : ∀ N, ∃ n ≥ N, a n < f n) :
    ∀ (r L B : ℕ), 1 ≤ L →
      ∃ S : Finset ℕ,
        (∀ i ∈ S, L ≤ i) ∧
        (0 < r → S.Nonempty) ∧
        2 ^ (B + 1) ∣ ∑ i ∈ S, a i ∧
        greedyCover (G f) (le_G f) (∑ i ∈ S, a i) = r := by
  intro r
  induction r with
  | zero =>
    intro L B _
    refine ⟨∅, ?_, ?_, ?_, ?_⟩
    · intro i hi; simp at hi
    · intro h; omega
    · simp
    · simp [greedyCover_zero]
  | succ r ih =>
    intro L B hL
    obtain ⟨I, U, hI_ne, hI_bounds, hI_pos, hI_v2, hI_lt⟩ :=
      exists_block_interval f a ha hinf L B hL
    set m := ∑ i ∈ I, a i
    set L' := max L U
    have hL' : 1 ≤ L' := le_trans hL (le_max_left L U)
    obtain ⟨S', hS'_ge, _, hS'_dvd, hS'_cov⟩ := ih L' (G f (v2 m)) hL'
    have hdisj : Disjoint I S' := by
      rw [Finset.disjoint_left]
      intro i hiI hiS'
      have hi_lt : i < U := (hI_bounds i hiI).2
      have hi_ge : U ≤ i := le_trans (le_max_right L U) (hS'_ge i hiS')
      omega
    refine ⟨I ∪ S', ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hiI | hiS'
      · exact (hI_bounds i hiI).1
      · exact le_trans (le_max_left L U) (hS'_ge i hiS')
    · intro _
      exact hI_ne.mono Finset.subset_union_left
    · rw [Finset.sum_union hdisj]
      have hd1 : 2 ^ (B + 1) ∣ m :=
        dvd_trans (Nat.pow_dvd_pow 2 (by omega : B + 1 ≤ v2 m)) (two_pow_v2_dvd m)
      have hBG : B + 1 ≤ G f (v2 m) + 1 := by
        have h1 : v2 m ≤ G f (v2 m) := le_G f (v2 m)
        omega
      have hd2 : 2 ^ (B + 1) ∣ ∑ i ∈ S', a i :=
        dvd_trans (Nat.pow_dvd_pow 2 hBG) hS'_dvd
      exact dvd_add hd1 hd2
    · rw [Finset.sum_union hdisj]
      rw [greedyCover_add_block (G f) (le_G f) hI_pos hI_lt hS'_dvd, hS'_cov]
      omega

/-- **Strong $\aleph_0$-colouring theorem (JSP-000788 / Erdős #948):**
    For every function `f : ℕ → ℕ`, there exists an `ℕ`-colouring `c : ℕ → ℕ` such that
    for every strictly increasing sequence `a : ℕ → ℕ` satisfying `a n < f n` infinitely often,
    the finite nonempty subset sums of `a` hit every colour in `ℕ`. -/
theorem erdos_948_nat_coloring (f : ℕ → ℕ) :
    ∃ c : ℕ → ℕ,
      ∀ (a : ℕ → ℕ), StrictMono a → (∀ N, ∃ n ≥ N, a n < f n) →
        ∀ col : ℕ, ∃ S : Finset ℕ, S.Nonempty ∧ c (∑ i ∈ S, a i) = col := by
  refine ⟨fun x => greedyCover (G f) (le_G f) x - 1, ?_⟩
  intro a ha hinf col
  obtain ⟨S, _, hne, _, hcov⟩ :=
    exists_finset_greedyCover_eq f a ha hinf (col + 1) 1 0 le_rfl
  refine ⟨S, hne (Nat.succ_pos col), ?_⟩
  dsimp only
  omega

/-- **Finite `k`-colouring theorem (JSP-000788 / Erdős #948):**
    For every `f : ℕ → ℕ` and every `k > 0`, there exists a `k`-colouring `c : ℕ → Fin k`
    such that for every strictly increasing sequence `a : ℕ → ℕ` with `a n < f n` infinitely
    often, the finite nonempty subset sums of `a` attain all `k` colours. -/
theorem erdos_948_fin_coloring (f : ℕ → ℕ) (k : ℕ) (hk : 0 < k) :
    ∃ c : ℕ → Fin k,
      ∀ (a : ℕ → ℕ), StrictMono a → (∀ N, ∃ n ≥ N, a n < f n) →
        ∀ col : Fin k, ∃ S : Finset ℕ, S.Nonempty ∧ c (∑ i ∈ S, a i) = col := by
  obtain ⟨c, hc⟩ := erdos_948_nat_coloring f
  refine ⟨fun x => ⟨c x % k, Nat.mod_lt _ hk⟩, ?_⟩
  intro a ha hinf col
  obtain ⟨S, hne, hcol⟩ := hc a ha hinf col.val
  refine ⟨S, hne, ?_⟩
  apply Fin.ext
  simp [hcol, Nat.mod_eq_of_lt col.isLt]

/-- **Exact negative resolution of Erdős Problem #948 (JSP-000788):**
    There do NOT exist a growth function `f : ℕ → ℕ` and a positive number of colours `k`
    such that every `k`-colouring of `ℕ` admits a strictly increasing sequence of positive
    integers `a` with `a n < f n` infinitely often whose finite nonempty subset sums omit
    some colour. -/
theorem erdos_948_disproof :
    ¬ ∃ (f : ℕ → ℕ) (k : ℕ), 0 < k ∧
        ∀ c : ℕ → Fin k,
          ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
            (∀ N, ∃ n ≥ N, a n < f n) ∧
            ∃ col : Fin k, ∀ S : Finset ℕ, S.Nonempty → c (∑ i ∈ S, a i) ≠ col := by
  rintro ⟨f, k, hk, h⟩
  obtain ⟨c, hc⟩ := erdos_948_fin_coloring f k hk
  obtain ⟨a, ha, _, hinf, col, hmiss⟩ := h c
  obtain ⟨S, hne, hhit⟩ := hc a ha hinf col
  exact hmiss S hne hhit

/-- Equivalent formulation using `Set.Infinite {n : ℕ | a n < f n}` on positive integers. -/
theorem erdos_948_disproof_infinite :
    ¬ ∃ (f : ℕ → ℕ) (k : ℕ), 0 < k ∧
        ∀ c : ℕ → Fin k,
          ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
            {n : ℕ | a n < f n}.Infinite ∧
            ∃ col : Fin k, ∀ S : Finset ℕ, S.Nonempty → c (∑ i ∈ S, a i) ≠ col := by
  rintro ⟨f, k, hk, h⟩
  obtain ⟨c, hc⟩ := erdos_948_fin_coloring f k hk
  obtain ⟨a, ha, _, hinf, col, hmiss⟩ := h c
  have hinf_nat : ∀ N, ∃ n ≥ N, a n < f n := by
    intro N
    obtain ⟨n, hn_mem, hn_gt⟩ := hinf.exists_gt N
    exact ⟨n, le_of_lt hn_gt, hn_mem⟩
  obtain ⟨S, hne, hhit⟩ := hc a ha hinf_nat col
  exact hmiss S hne hhit

end JSP000788
