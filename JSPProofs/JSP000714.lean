import Mathlib

/-!
# JSP-000714 (Erdős Problem #861): Counting Sidon Subsets of {1, ..., N}

A subset `S ⊆ {1, ..., N}` is a *Sidon set* (or `B₂`-set) if all unordered pairwise sums
`a + b` (`a, b ∈ S`) are distinct. Let `f(N)` be the maximum cardinality of a Sidon subset
of `{1, ..., N}` and `A(N)` be the total number of Sidon subsets of `{1, ..., N}`.

Cameron and Erdős (1990) and Erdős (1992) asked:
1. Is it true that `A(N) / 2^{f(N)} → ∞` as `N → ∞`?  (**Yes.**)
2. Is it true that `A(N) = 2^{(1 + o(1)) f(N)}`?  (**No.**)

## Proof overview

1. **Lindström (1969) / Erdős–Turán (1941) upper bound (`erdos_turan_sidon_upper`)**:
   For every `N` and every Sidon subset `S ⊆ {1, ..., N}`,
   `|S| ≤ √N + N^{1/4} + 1`.
   Proved via the elementary telescoping sum of the `m`-nearest differences `a_{i+r} - a_i`.

2. **Ruzsa (1993) modular Sidon sets (`exists_ruzsa_modular_sidon`)**:
   For every prime `p`, using a primitive root `g ∈ (ZMod p)ˣ` and the Chinese Remainder
   Theorem mod `M = p(p - 1)`, there exists `S ⊆ {1, ..., M}` of size `p - 1` whose
   pairwise sums are all distinct modulo `M`.

3. **Saxton–Thomason multi-shift encoding with cyclic averaging (`sidon_count_from_prime`)**:
   Writing `N = K * M + r`, averaging over cyclic translates modulo `M` produces a modular
   Sidon set `S_t ⊆ {1, ..., M}` with at least `(p - 1) * r / M` elements in `{1, ..., r}`.
   Assigning each `s ∈ S_t` either `∅` or a shift `s + j * M ≤ N` yields an injection into
   Sidon subsets of `{1, ..., N}`, giving `A(N) ≥ (K + 2)^{c₁} * (K + 1)^{p - 1 - c₁}`.

4. **Bertrand's postulate over `α ∈ (1/4, 1/2]` (`sidon_count_exponential_lower`)**:
   Picking a prime `p ∈ (⌊√N / 4⌋, 2 ⌊√N / 4⌋]` gives `K ∈ {4, ..., 16}`, where every
   interval yields `A(N) ≥ 2^{(201/200) √N - 5}` for all sufficiently large `N`.
   Combining with `f(N) ≤ √N + N^{1/4} + 1` resolves both questions of Erdős Problem #861
   (`erdos_861`).
-/

namespace JSP000714

open scoped BigOperators
open Finset Filter

/-- A finite set of natural numbers is a Sidon set (`B₂`-set) if all unordered pairwise sums
`a + b` (`a, b ∈ S`) are distinct. -/
def IsSidon (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

instance (S : Finset ℕ) : Decidable (IsSidon S) := by
  unfold IsSidon
  infer_instance

/-- The finite set of all Sidon subsets of `{1, ..., N}`. -/
def sidonSubsets (N : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 N).powerset.filter IsSidon

/-- `A(N)`: the number of Sidon subsets of `{1, ..., N}`. -/
def sidonCount (N : ℕ) : ℕ :=
  (sidonSubsets N).card

/-- `f(N)`: the maximum cardinality of a Sidon subset of `{1, ..., N}`. -/
def maxSidonSize (N : ℕ) : ℕ :=
  (sidonSubsets N).sup Finset.card

lemma empty_mem_sidonSubsets (N : ℕ) : (∅ : Finset ℕ) ∈ sidonSubsets N := by
  simp [sidonSubsets, IsSidon]

lemma card_le_maxSidonSize {N : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 N) (hS : IsSidon S) :
    S.card ≤ maxSidonSize N := by
  apply Finset.le_sup (f := Finset.card)
  simp [sidonSubsets, hsub, hS]

lemma exists_maxSidonSize (N : ℕ) :
    ∃ S ∈ sidonSubsets N, S.card = maxSidonSize N := by
  have hne : (sidonSubsets N).Nonempty := ⟨∅, empty_mem_sidonSubsets N⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (sidonSubsets N) Finset.card hne
  refine ⟨S, hS, le_antisymm (Finset.le_sup (f := Finset.card) hS) ?_⟩
  exact Finset.sup_le fun T hT => hmax T hT

/-! ### Part 1: Lindström (1969) / Erdős–Turán (1941) upper bound -/

/-- The sum of a finite set of positive natural numbers is at least `|D| * (|D| + 1) / 2`. -/
private lemma two_mul_sum_ge_card_mul_succ {D : Finset ℕ} (hpos : ∀ x ∈ D, 1 ≤ x) :
    D.card * (D.card + 1) ≤ 2 * ∑ x ∈ D, x := by
  induction D using Finset.strongInduction with
  | H D ih =>
    by_cases hne : D.Nonempty
    · let M := D.max' hne
      have hM_mem : M ∈ D := Finset.max'_mem D hne
      have hM_ge : D.card ≤ M := by
        have hsub : D ⊆ Finset.Icc 1 M := fun x hx =>
          Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' D x hx⟩
        calc D.card ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
          _ = M := by simp
      let D' := D.erase M
      have hss : D' ⊂ D := Finset.erase_ssubset hM_mem
      have hpos' : ∀ x ∈ D', 1 ≤ x := fun x hx => hpos x (Finset.mem_of_mem_erase hx)
      have hih := ih D' hss hpos'
      have hcard : D.card = D'.card + 1 := (Finset.card_erase_add_one hM_mem).symm
      have hsum : ∑ x ∈ D, x = (∑ x ∈ D', x) + M := by
        rw [← Finset.sum_erase_add D (fun x => x) hM_mem]
      rw [hcard, hsum]
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

/-- Telescoping identity for a strictly monotone function on `ℕ`:
`∑ i ∈ range (k - r), (a (i + r) - a i) ≤ r * N` whenever `1 ≤ a i ≤ N`. -/
private lemma sum_step_diff_le {a : ℕ → ℕ} {k r N : ℕ}
    (hmono : ∀ i j, i < j → j < k → a i < a j)
    (hle : ∀ i < k, a i ≤ N) (hr : r ≤ k) :
    ∑ i ∈ Finset.range (k - r), (a (i + r) - a i) ≤ r * N := by
  have hcast : ∀ i ∈ Finset.range (k - r), a i ≤ a (i + r) := by
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hr0 : r = 0
    · subst hr0; simp
    · exact le_of_lt (hmono i (i + r) (by omega) (by omega))
  have hadd : (∑ i ∈ Finset.range (k - r), (a (i + r) - a i)) +
      ∑ i ∈ Finset.range (k - r), a i =
      ∑ i ∈ Finset.range (k - r), a (i + r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hcast i hi)
  have hshift : (∑ i ∈ Finset.range (k - r), a (i + r)) + ∑ i ∈ Finset.range r, a i =
      ∑ i ∈ Finset.range k, a i := by
    rw [add_comm]
    have hsplit : k = r + (k - r) := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [add_comm]
  have htail : (∑ i ∈ Finset.range (k - r), a i) +
      ∑ i ∈ Finset.range r, a ((k - r) + i) = ∑ i ∈ Finset.range k, a i := by
    have hsplit : k = (k - r) + r := by omega
    conv_rhs => rw [hsplit, Finset.sum_range_add]
  have hbd : ∑ i ∈ Finset.range r, a ((k - r) + i) ≤ r * N := by
    calc ∑ i ∈ Finset.range r, a ((k - r) + i)
        ≤ ∑ _i ∈ Finset.range r, N :=
          Finset.sum_le_sum fun i hi => hle ((k - r) + i) (by rw [Finset.mem_range] at hi; omega)
      _ = r * N := by simp
  omega

/-- Lindström (1969) / Erdős–Turán (1941) upper bound:
every Sidon subset `S ⊆ {1, ..., N}` satisfies `|S| ≤ √N + N^{1/4} + 1`. -/
theorem erdos_turan_sidon_upper {N : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 N) (hS : IsSidon S) :
    (S.card : ℝ) ≤ Real.sqrt N + (N : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
  set k := S.card
  set m : ℕ := Nat.sqrt (Nat.sqrt N) + 1
  have hm_pos : 1 ≤ m := by omega
  -- If `k ≤ m`, the bound is immediate since `m ≤ N^{1/4} + 1`.
  have hquart_nonneg : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  have hm_le : (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
    have h1 : ((Nat.sqrt (Nat.sqrt N) : ℕ) : ℝ) ^ 4 ≤ (N : ℝ) := by
      have hsq1 : (Nat.sqrt (Nat.sqrt N)) ^ 2 ≤ Nat.sqrt N := by
        simpa [sq] using Nat.sqrt_le (Nat.sqrt N)
      have hsq2 : (Nat.sqrt N) ^ 2 ≤ N := by
        simpa [sq] using Nat.sqrt_le N
      have hnat : (Nat.sqrt (Nat.sqrt N)) ^ 4 ≤ N := by
        calc (Nat.sqrt (Nat.sqrt N)) ^ 4
            = ((Nat.sqrt (Nat.sqrt N)) ^ 2) ^ 2 := by ring
          _ ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left hsq1 2
          _ ≤ N := hsq2
      exact_mod_cast hnat
    have h2 : ((Nat.sqrt (Nat.sqrt N) : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have hnn : (0 : ℝ) ≤ (Nat.sqrt (Nat.sqrt N) : ℝ) := Nat.cast_nonneg _
      calc (Nat.sqrt (Nat.sqrt N) : ℝ)
          = ((Nat.sqrt (Nat.sqrt N) : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_mul hnn]; norm_num
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
            apply Real.rpow_le_rpow (by positivity)
            · simpa [Real.rpow_natCast] using h1
            · norm_num
    push_cast [m]
    linarith
  have hquart_le_m : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) := by
    have hlt1 : Nat.sqrt N < (Nat.sqrt (Nat.sqrt N) + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt N)
    have hlt2 : N < (Nat.sqrt N + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt N
    have hnat : N ≤ m ^ 4 := by
      have hle1 : Nat.sqrt N + 1 ≤ m ^ 2 := by
        dsimp [m]; omega
      calc N ≤ (Nat.sqrt N + 1) ^ 2 := Nat.le_of_lt hlt2
        _ ≤ (m ^ 2) ^ 2 := Nat.pow_le_pow_left hle1 2
        _ = m ^ 4 := by ring
    have hreal : (N : ℝ) ≤ (m : ℝ) ^ 4 := by exact_mod_cast hnat
    have hnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    calc (N : ℝ) ^ ((1 : ℝ) / 4)
        ≤ ((m : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
          apply Real.rpow_le_rpow (Nat.cast_nonneg _)
          · simpa [Real.rpow_natCast] using hreal
          · norm_num
      _ = (m : ℝ) := by
          rw [← Real.rpow_mul hnn]; norm_num
  by_cases hkm : k ≤ m
  · have hkr : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
    have hsqnn : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
    linarith
  push Not at hkm
  -- Enumerate `S` in strictly increasing order `a 0 < a 1 < ... < a (k - 1)`.
  let emb := S.orderEmbOfFin (rfl : S.card = k)
  let a : ℕ → ℕ := fun i => if h : i < k then emb ⟨i, h⟩ else 0
  have ha_mem : ∀ i < k, a i ∈ S := fun i hi => by
    simp only [a, dite_eq_left, hi]
    exact Finset.orderEmbOfFin_mem S rfl ⟨i, hi⟩
  have ha_mono : ∀ i j, i < j → j < k → a i < a j := fun i j hij hjk => by
    have hik : i < k := lt_trans hij hjk
    simp only [a, dite_eq_left, hik, hjk]
    exact emb.strictMono (by exact hij)
  have ha_le : ∀ i < k, a i ≤ N := fun i hi =>
    (Finset.mem_Icc.mp (hsub (ha_mem i hi))).2
  -- Index set `I = {(r, i) | 1 ≤ r ≤ m, i < k - r}`
  let I : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.Icc 1 m).sigma fun r => Finset.range (k - r)
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun p => a (p.2 + p.1) - a p.2
  have hf_inj : Set.InjOn f I := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨r₁, i₁⟩
    rcases p₂ with ⟨r₂, i₂⟩
    simp only [I, Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp₁ hp₂
    simp only [f] at heq
    have hlt1 : a i₁ < a (i₁ + r₁) := ha_mono i₁ (i₁ + r₁) (by omega) (by omega)
    have hlt2 : a i₂ < a (i₂ + r₂) := ha_mono i₂ (i₂ + r₂) (by omega) (by omega)
    have hsum_eq : a (i₁ + r₁) + a i₂ = a (i₂ + r₂) + a i₁ := by omega
    have hsid := hS _ (ha_mem (i₁ + r₁) (by omega)) _ (ha_mem i₂ (by omega))
      _ (ha_mem (i₂ + r₂) (by omega)) _ (ha_mem i₁ (by omega)) hsum_eq
    rcases hsid with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hi_eq : i₁ = i₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_lt (ha_mono i₁ i₂ hlt (by omega)) h2.symm
        · exact ne_of_gt (ha_mono i₂ i₁ hgt (by omega)) h2.symm
      have hir_eq : i₁ + r₁ = i₂ + r₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_lt (ha_mono (i₁ + r₁) (i₂ + r₂) hlt (by omega)) h1
        · exact ne_of_gt (ha_mono (i₂ + r₂) (i₁ + r₁) hgt (by omega)) h1
      have hr_eq : r₁ = r₂ := by omega
      subst hi_eq; subst hr_eq; rfl
    · omega
  let D := I.image f
  have hD_card : D.card = I.card := Finset.card_image_of_injOn hf_inj
  have hD_pos : ∀ x ∈ D, 1 ≤ x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨r, i⟩, hp, rfl⟩
    simp only [I, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
    have hlt : a i < a (i + r) := ha_mono i (i + r) (by omega) (by omega)
    dsimp [f]; omega
  have hD_sum_eq : ∑ x ∈ D, x = ∑ r ∈ Finset.Icc 1 m, ∑ i ∈ Finset.range (k - r), (a (i + r) - a i) := by
    rw [Finset.sum_image (fun x hx y hy hxy => hf_inj hx hy hxy)]
    rw [Finset.sum_sigma]
  have hD_sum_le : ∑ x ∈ D, x ≤ ∑ r ∈ Finset.Icc 1 m, r * N := by
    rw [hD_sum_eq]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    exact sum_step_diff_le ha_mono ha_le (by omega)
  have h2sum_r : 2 * ∑ r ∈ Finset.Icc 1 m, r = m * (m + 1) := by
    have h1 : ∑ r ∈ Finset.Icc 1 m, r = ∑ r ∈ Finset.range (m + 1), r := by
      have : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [this, Finset.sum_insert (by simp)]
      simp
    rw [h1, mul_comm]
    simpa [mul_comm] using Finset.sum_range_id_mul_two (m + 1)
  have hI_card : 2 * I.card = 2 * m * k - m * (m + 1) := by
    have hc : I.card = ∑ r ∈ Finset.Icc 1 m, (k - r) := by
      simp [I, Finset.card_sigma]
    have hadd : (∑ r ∈ Finset.Icc 1 m, (k - r)) + ∑ r ∈ Finset.Icc 1 m, r = m * k := by
      rw [← Finset.sum_add_distrib]
      have hcongr : ∑ r ∈ Finset.Icc 1 m, (k - r + r) = ∑ _r ∈ Finset.Icc 1 m, k := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_Icc] at hr; omega
      rw [hcongr]
      simp
    have h2mk : 2 * (m * k) = 2 * m * k := by ring
    omega
  have h2sum_le : 2 * ∑ x ∈ D, x ≤ m * (m + 1) * N := by
    calc 2 * ∑ x ∈ D, x
        ≤ 2 * ∑ r ∈ Finset.Icc 1 m, r * N := Nat.mul_le_mul_left 2 hD_sum_le
      _ = (2 * ∑ r ∈ Finset.Icc 1 m, r) * N := by rw [← Finset.sum_mul]; ring
      _ = m * (m + 1) * N := by rw [h2sum_r]
  have hlow := two_mul_sum_ge_card_mul_succ hD_pos
  rw [hD_card] at hlow
  have hM_sq : I.card ^ 2 ≤ m * (m + 1) * N := by nlinarith
  -- Translate to ℝ: `m * k - m(m+1)/2 = I.card ≤ √(m(m+1)N)`
  have hI_real : (I.card : ℝ) = (m : ℝ) * (k : ℝ) - (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    have hle_nat : m * (m + 1) ≤ 2 * m * k := by
      have : m + 1 ≤ 2 * k := by omega
      nlinarith
    have hcast : (2 * I.card : ℝ) + (m * (m + 1) : ℝ) = (2 * m * k : ℝ) := by
      exact_mod_cast (show 2 * I.card + m * (m + 1) = 2 * m * k by omega)
    linarith
  have hI_le_sqrt : (I.card : ℝ) ≤ Real.sqrt ((m : ℝ) * ((m : ℝ) + 1) * (N : ℝ)) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    exact_mod_cast hM_sq
  -- Elementary bound: `√(m(m+1)N) ≤ (m + 1/2) * √N`
  have hsqrt_bd : Real.sqrt ((m : ℝ) * ((m : ℝ) + 1) * (N : ℝ)) ≤ ((m : ℝ) + 1 / 2) * Real.sqrt N := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by positivity
  -- Divide `m * k ≤ (m + 1/2) * √N + m(m+1)/2` by `m`:
  have hmk : (m : ℝ) * (k : ℝ) ≤ ((m : ℝ) + 1 / 2) * Real.sqrt N + (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    linarith
  have hk_div : (k : ℝ) ≤ Real.sqrt N + Real.sqrt N / (2 * (m : ℝ)) + ((m : ℝ) + 1) / 2 := by
    have h1 : (m : ℝ) * (k : ℝ) ≤ (m : ℝ) * (Real.sqrt N + Real.sqrt N / (2 * (m : ℝ)) + ((m : ℝ) + 1) / 2) := by
      have : (m : ℝ) * (Real.sqrt N / (2 * (m : ℝ))) = Real.sqrt N / 2 := by field_simp
      linarith
    exact le_of_mul_le_mul_left h1 hm_pos_r
  -- Bound `√N / (2m) ≤ N^{1/4} / 2`
  have hterm1 : Real.sqrt N / (2 * (m : ℝ)) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) / 2 := by
    by_cases hN0 : N = 0
    · subst hN0; simp
    have hq_pos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 4) := by positivity
    have hsq_eq : Real.sqrt N = (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : (0 : ℝ) < N)]
      norm_num
    rw [hsq_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

lemma maxSidonSize_le (N : ℕ) :
    (maxSidonSize N : ℝ) ≤ Real.sqrt N + (N : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
  obtain ⟨S, hS, hcard⟩ := exists_maxSidonSize N
  rw [← hcard]
  simp only [sidonSubsets, Finset.mem_filter, Finset.mem_powerset] at hS
  exact erdos_turan_sidon_upper hS.1 hS.2

/-! ### Part 2: Ruzsa (1993) modular Sidon sets -/

/-- A subset `S ⊆ {1, ..., M}` is a *modular Sidon set* modulo `M` if all unordered
pairwise sums of elements of `S` are distinct modulo `M`. -/
def IsModSidon (M : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    (a + b) % M = (c + d) % M → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Ruzsa's construction (1993): for every prime `p`, there exists a modular Sidon set
`S ⊆ {1, ..., p(p - 1)}` of cardinality `p - 1` modulo `M = p(p - 1)`. -/
lemma exists_ruzsa_modular_sidon {p : ℕ} (hp : p.Prime) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (p * (p - 1)) ∧ S.card = p - 1 ∧
      IsModSidon (p * (p - 1)) S := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  set M := p * (p - 1)
  have hM_pos : 0 < M := Nat.mul_pos hp.pos (by omega)
  -- Pick a generator `g` of the cyclic group `(ZMod p)ˣ`.
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard_units : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_units]
  -- Every `k ∈ {1, ..., p - 1}` is a unit mod `p`, so `k ≡ g^{e(k)} (mod p)` for some `e(k) < p - 1`.
  have hex_exp : ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → ∃ e : ℕ, e < p - 1 ∧ ((g ^ e : (ZMod p)ˣ) : ZMod p) = (k : ZMod p) := by
    intro k hk1 hkp
    have hk_ne : (k : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h0
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    let u : (ZMod p)ˣ := Units.mk0 (k : ZMod p) hk_ne
    have hmem : u ∈ Subgroup.zpowers g := hg u
    rw [Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨m, hm⟩ := hmem
    have hgp : g ^ (p - 1 : ℕ) = 1 := by
      rw [← hord_g]; exact pow_orderOf_eq_one g
    have hm_mod : g ^ ((m % (p - 1 : ℤ)).toNat) = u := by
      have hp1_pos : (0 : ℤ) < (p - 1 : ℤ) := by omega
      have hnonneg : 0 ≤ m % (p - 1 : ℤ) := Int.emod_nonneg m (ne_of_gt hp1_pos)
      have hdiv : m = (p - 1 : ℤ) * (m / (p - 1 : ℤ)) + m % (p - 1 : ℤ) :=
        (Int.mul_ediv_add_emod m (p - 1 : ℤ)).symm
      have h1 : g ^ m = (g ^ (p - 1 : ℤ)) ^ (m / (p - 1 : ℤ)) * g ^ (m % (p - 1 : ℤ)) := by
        conv_lhs => rw [hdiv]
        rw [zpow_add, zpow_mul]
      have h2 : g ^ (p - 1 : ℤ) = 1 := by
        have : (p - 1 : ℤ) = ((p - 1 : ℕ) : ℤ) := by omega
        rw [this, zpow_natCast, hgp]
      rw [h2, one_zpow, one_mul] at h1
      rw [← hm, h1]
      have h3 : ((m % (p - 1 : ℤ)).toNat : ℤ) = m % (p - 1 : ℤ) := Int.toNat_of_nonneg hnonneg
      rw [← zpow_natCast, h3]
    refine ⟨(m % (p - 1 : ℤ)).toNat, ?_, ?_⟩
    · have hp1_pos : (0 : ℤ) < (p - 1 : ℤ) := by omega
      have hlt : m % (p - 1 : ℤ) < (p - 1 : ℤ) := Int.emod_lt_of_pos m hp1_pos
      omega
    · rw [hm_mod]; rfl
  choose exp hexp_lt hexp_eq using hex_exp
  -- Coprimality of `p` and `p - 1`
  have hcop : Nat.Coprime p (p - 1) := by
    have : p = (p - 1) + 1 := by omega
    rw [this]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (p - 1))
  -- Build `s(k) ∈ {1, ..., M}` via CRT: `(s k - 1) ≡ k [MOD p]` and `(s k - 1) ≡ exp k [MOD p - 1]`.
  let s0 : ℕ → ℕ := fun k =>
    if h : 1 ≤ k ∧ k ≤ p - 1 then
      (Nat.chineseRemainder hcop k (exp k h.1 h.2)).val % M
    else 0
  let s : ℕ → ℕ := fun k => s0 k + 1
  have hs0_mod_p : ∀ k, 1 ≤ k → k ≤ p - 1 → s0 k ≡ k [MOD p] := by
    intro k hk1 hkp
    have hcond : 1 ≤ k ∧ k ≤ p - 1 := ⟨hk1, hkp⟩
    simp only [s0, hcond]
    have hcrt := (Nat.chineseRemainder hcop k (exp k hk1 hkp)).property.1
    have hmod : (Nat.chineseRemainder hcop k (exp k hk1 hkp)).val % M ≡
        (Nat.chineseRemainder hcop k (exp k hk1 hkp)).val [MOD p] := by
      have hdvd : p ∣ M := dvd_mul_right p (p - 1)
      exact Nat.ModEq.of_dvd hdvd (Nat.mod_modEq _ M)
    exact hmod.trans hcrt
  have hs0_mod_pm1 : ∀ k (hk1 : 1 ≤ k) (hkp : k ≤ p - 1), s0 k ≡ exp k hk1 hkp [MOD p - 1] := by
    intro k hk1 hkp
    have hcond : 1 ≤ k ∧ k ≤ p - 1 := ⟨hk1, hkp⟩
    simp only [s0, hcond]
    have hcrt := (Nat.chineseRemainder hcop k (exp k hk1 hkp)).property.2
    have hmod : (Nat.chineseRemainder hcop k (exp k hk1 hkp)).val % M ≡
        (Nat.chineseRemainder hcop k (exp k hk1 hkp)).val [MOD p - 1] := by
      have hdvd : (p - 1) ∣ M := dvd_mul_left (p - 1) p
      exact Nat.ModEq.of_dvd hdvd (Nat.mod_modEq _ M)
    exact hmod.trans hcrt
  have hs_mem_Icc : ∀ k ∈ Finset.Icc 1 (p - 1), s k ∈ Finset.Icc 1 M := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    have hlt : s0 k < M := by
      simp only [s0, hk]
      exact Nat.mod_lt _ hM_pos
    dsimp [s]; omega
  have hs_inj : Set.InjOn s (Finset.Icc 1 (p - 1)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have hs0_eq : s0 a = s0 b := by dsimp [s] at hab; omega
    have hmod : a ≡ b [MOD p] :=
      (hs0_mod_p a ha.1 ha.2).symm.trans (hs0_eq ▸ hs0_mod_p b hb.1 hb.2)
    have ha_lt : a < p := by omega
    have hb_lt : b < p := by omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
    exact hmod
  refine ⟨(Finset.Icc 1 (p - 1)).image s, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    exact hs_mem_Icc k hk
  · rw [Finset.card_image_of_injOn hs_inj]
    simp
  · -- Prove `IsModSidon M`
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hmodM
    rcases Finset.mem_image.mp hx₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hx₃ with ⟨c, hc, rfl⟩
    rcases Finset.mem_image.mp hx₄ with ⟨d, hd, rfl⟩
    rw [Finset.mem_Icc] at ha hb hc hd
    have hmodeqM : s0 a + s0 b ≡ s0 c + s0 d [MOD M] := by
      have h1 : (s0 a + s0 b) + 2 ≡ (s0 c + s0 d) + 2 [MOD M] := by
        show (s0 a + s0 b + 2) % M = (s0 c + s0 d + 2) % M
        have hL : s0 a + s0 b + 2 = s a + s b := by dsimp [s]; omega
        have hR : s0 c + s0 d + 2 = s c + s d := by dsimp [s]; omega
        rw [hL, hR]
        exact hmodM
      exact Nat.ModEq.add_right_cancel' 2 h1
    -- Modulo `p`: `a + b = c + d` in `ZMod p`
    have hmod_p : a + b ≡ c + d [MOD p] := by
      have h1 := Nat.ModEq.of_dvd (dvd_mul_right p (p - 1)) hmodeqM
      have hl := (hs0_mod_p a ha.1 ha.2).add (hs0_mod_p b hb.1 hb.2)
      have hr := (hs0_mod_p c hc.1 hc.2).add (hs0_mod_p d hd.1 hd.2)
      exact hl.symm.trans (h1.trans hr)
    have hsum_zmod : (a : ZMod p) + (b : ZMod p) = (c : ZMod p) + (d : ZMod p) := by
      rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
      exact hmod_p
    -- Modulo `p - 1`: `exp a + exp b ≡ exp c + exp d [MOD p - 1]`, hence `a * b = c * d` in `ZMod p`.
    have hmod_pm1 : exp a ha.1 ha.2 + exp b hb.1 hb.2 ≡ exp c hc.1 hc.2 + exp d hd.1 hd.2 [MOD p - 1] := by
      have h1 := Nat.ModEq.of_dvd (dvd_mul_left (p - 1) p) hmodeqM
      have hl := (hs0_mod_pm1 a ha.1 ha.2).add (hs0_mod_pm1 b hb.1 hb.2)
      have hr := (hs0_mod_pm1 c hc.1 hc.2).add (hs0_mod_pm1 d hd.1 hd.2)
      exact hl.symm.trans (h1.trans hr)
    have hpow_eq : g ^ (exp a ha.1 ha.2 + exp b hb.1 hb.2) =
        g ^ (exp c hc.1 hc.2 + exp d hd.1 hd.2) := by
      have hgp : g ^ (p - 1) = 1 := by rw [← hord_g]; exact pow_orderOf_eq_one g
      have hrem : ∀ n : ℕ, g ^ n = g ^ (n % (p - 1)) := by
        intro n
        conv_lhs => rw [← Nat.div_add_mod n (p - 1)]
        rw [pow_add, pow_mul, hgp, one_pow, one_mul]
      calc g ^ (exp a ha.1 ha.2 + exp b hb.1 hb.2)
          = g ^ ((exp a ha.1 ha.2 + exp b hb.1 hb.2) % (p - 1)) := hrem _
        _ = g ^ ((exp c hc.1 hc.2 + exp d hd.1 hd.2) % (p - 1)) := congrArg (g ^ ·) hmod_pm1
        _ = g ^ (exp c hc.1 hc.2 + exp d hd.1 hd.2) := (hrem _).symm
    have hprod_zmod : (a : ZMod p) * (b : ZMod p) = (c : ZMod p) * (d : ZMod p) := by
      have hcoe := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hpow_eq
      simp only [pow_add, Units.val_mul] at hcoe
      rw [hexp_eq a ha.1 ha.2, hexp_eq b hb.1 hb.2, hexp_eq c hc.1 hc.2, hexp_eq d hd.1 hd.2] at hcoe
      exact hcoe
    -- Factor `(a - c)(a - d) = 0` in the field `ZMod p`!
    have hquad : ((a : ZMod p) - (c : ZMod p)) * ((a : ZMod p) - (d : ZMod p)) = 0 := by
      calc ((a : ZMod p) - (c : ZMod p)) * ((a : ZMod p) - (d : ZMod p))
          = (a : ZMod p) * (a : ZMod p) - (a : ZMod p) * ((c : ZMod p) + (d : ZMod p)) +
              (c : ZMod p) * (d : ZMod p) := by ring
        _ = (a : ZMod p) * (a : ZMod p) - (a : ZMod p) * ((a : ZMod p) + (b : ZMod p)) +
              (a : ZMod p) * (b : ZMod p) := by rw [← hsum_zmod, ← hprod_zmod]
        _ = 0 := by ring
    have hzero := mul_eq_zero.mp hquad
    have hnat_eq : ∀ u v : ℕ, u < p → v < p → (u : ZMod p) = (v : ZMod p) → u = v := by
      intro u v hu hv huv
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at huv
      exact huv
    rcases hzero with hac | had
    · have hac' : (a : ZMod p) = (c : ZMod p) := sub_eq_zero.mp hac
      have hbd' : (b : ZMod p) = (d : ZMod p) := by linear_combination hsum_zmod - hac'
      left
      refine ⟨congrArg s (hnat_eq a c (by omega) (by omega) hac'),
              congrArg s (hnat_eq b d (by omega) (by omega) hbd')⟩
    · have had' : (a : ZMod p) = (d : ZMod p) := sub_eq_zero.mp had
      have hbc' : (b : ZMod p) = (c : ZMod p) := by linear_combination hsum_zmod - had'
      right
      refine ⟨congrArg s (hnat_eq a d (by omega) (by omega) had'),
              congrArg s (hnat_eq b c (by omega) (by omega) hbc')⟩

/-! ### Part 3: Cyclic averaging and multi-shift Sidon encoding -/

/-- Cyclic shift modulo `M` landing in `{1, ..., M}`. -/
private def shiftMod (M t x : ℕ) : ℕ :=
  (x + t) % M + 1

private lemma shiftMod_mem_Icc {M t x : ℕ} (hM : 0 < M) :
    shiftMod M t x ∈ Finset.Icc 1 M := by
  rw [Finset.mem_Icc]
  dsimp [shiftMod]
  have := Nat.mod_lt (x + t) hM
  omega

private lemma shiftMod_injOn {M t : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 M) :
    Set.InjOn (shiftMod M t) S := by
  intro a ha b hb hab
  have ha' := Finset.mem_Icc.mp (hsub ha)
  have hb' := Finset.mem_Icc.mp (hsub hb)
  have hmod : (a + t) % M = (b + t) % M := by dsimp [shiftMod] at hab; omega
  have hmeq : a ≡ b [MOD M] := Nat.ModEq.add_right_cancel' t hmod
  -- Both `a, b ∈ {1, ..., M}`, so `a ≡ b [MOD M]` implies `a = b`.
  have hsub1 : a - 1 ≡ b - 1 [MOD M] := by
    have : (a - 1) + 1 ≡ (b - 1) + 1 [MOD M] := by
      rwa [Nat.sub_add_cancel ha'.1, Nat.sub_add_cancel hb'.1]
    exact Nat.ModEq.add_right_cancel' 1 this
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsub1
  omega

private lemma isModSidon_shiftMod {M t : ℕ} {S : Finset ℕ}
    (hS : IsModSidon M S) :
    IsModSidon M (S.image (shiftMod M t)) := by
  intro y₁ hy₁ y₂ hy₂ y₃ hy₃ y₄ hy₄ hmod
  rcases Finset.mem_image.mp hy₁ with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hy₂ with ⟨b, hb, rfl⟩
  rcases Finset.mem_image.mp hy₃ with ⟨c, hc, rfl⟩
  rcases Finset.mem_image.mp hy₄ with ⟨d, hd, rfl⟩
  have hmeq : a + b + (2 * t + 2) ≡ c + d + (2 * t + 2) [MOD M] := by
    have h1 : shiftMod M t a + shiftMod M t b ≡ a + b + (2 * t + 2) [MOD M] := by
      dsimp [shiftMod]
      have ha1 := Nat.mod_modEq (a + t) M
      have hb1 := Nat.mod_modEq (b + t) M
      have hsum := ha1.add hb1
      have h2 := hsum.add_right 2
      simpa [add_assoc, add_comm, add_left_comm, two_mul] using h2
    have h2 : shiftMod M t c + shiftMod M t d ≡ c + d + (2 * t + 2) [MOD M] := by
      dsimp [shiftMod]
      have hc1 := Nat.mod_modEq (c + t) M
      have hd1 := Nat.mod_modEq (d + t) M
      have hsum := hc1.add hd1
      have h3 := hsum.add_right 2
      simpa [add_assoc, add_comm, add_left_comm, two_mul] using h3
    exact h1.symm.trans (hmod.trans h2)
  have habcd : (a + b) % M = (c + d) % M := Nat.ModEq.add_right_cancel' (2 * t + 2) hmeq
  rcases hS a ha b hb c hc d hd habcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩

/-- Given any prime `p` and `N ≥ M = p(p - 1)`, writing `K = N / M` and `r = N % M`,
there exists `c₁ ≤ p - 1` with `M * c₁ ≥ (p - 1) * r` such that
`sidonCount N ≥ (K + 2) ^ c₁ * (K + 1) ^ (p - 1 - c₁)`. -/
lemma sidon_count_from_prime {p N : ℕ} (hp : p.Prime) :
    let M := p * (p - 1)
    let K := N / M
    let r := N % M
    ∃ c₁ : ℕ, c₁ ≤ p - 1 ∧ (p - 1) * r ≤ M * c₁ ∧
      (K + 2) ^ c₁ * (K + 1) ^ (p - 1 - c₁) ≤ sidonCount N := by
  intro M K r
  have hp2 : 2 ≤ p := hp.two_le
  have hM_pos : 0 < M := Nat.mul_pos hp.pos (by omega)
  have hN_eq : K * M + r = N := by
    simpa [K, r, mul_comm] using Nat.div_add_mod N M
  have hr_lt : r < M := Nat.mod_lt N hM_pos
  obtain ⟨S, hS_sub, hS_card, hS_sid⟩ := exists_ruzsa_modular_sidon hp
  -- Average `|(S.image (shiftMod M t)).filter (· ≤ r)|` over `t ∈ range M`.
  have hsum_avg : ∑ t ∈ Finset.range M, ((S.image (shiftMod M t)).filter (· ≤ r)).card =
      (p - 1) * r := by
    have hcard_eq : ∀ t ∈ Finset.range M,
        ((S.image (shiftMod M t)).filter (· ≤ r)).card =
        (S.filter (fun x => shiftMod M t x ≤ r)).card := by
      intro t _
      rw [Finset.filter_image]
      exact Finset.card_image_of_injOn (fun a ha b hb hab =>
        shiftMod_injOn hS_sub (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab)
    rw [Finset.sum_congr rfl hcard_eq]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ S, ∑ t ∈ Finset.range M, (if shiftMod M t x ≤ r then 1 else 0) = r := by
      intro x _
      -- `t ↦ (x + t) % M` is a bijection on `range M`, and `shiftMod M t x ≤ r ↔ (x + t) % M < r`.
      have hbij : Finset.image (fun t => (x + t) % M) (Finset.range M) = Finset.range M := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
          exact Finset.mem_range.mpr (Nat.mod_lt _ hM_pos)
        · rw [Finset.card_image_of_injOn]
          intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
          have hmeq : t₁ ≡ t₂ [MOD M] := Nat.ModEq.add_left_cancel' x heq
          rw [Nat.ModEq, Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] at hmeq
          exact hmeq
      have hcond : ∀ t ∈ Finset.range M,
          (if shiftMod M t x ≤ r then (1 : ℕ) else 0) =
          (if (x + t) % M < r then (1 : ℕ) else 0) := by
        intro t _
        have hiff : shiftMod M t x ≤ r ↔ (x + t) % M < r := by
          dsimp [shiftMod]; omega
        simp [hiff]
      rw [Finset.sum_congr rfl hcond]
      have hinj : Set.InjOn (fun t => (x + t) % M) (Finset.range M) := by
        intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
        have hmeq : t₁ ≡ t₂ [MOD M] := Nat.ModEq.add_left_cancel' x heq
        rw [Nat.ModEq, Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] at hmeq
        exact hmeq
      have hsum_img := Finset.sum_image (f := fun y => if y < r then (1 : ℕ) else 0)
        (g := fun t => (x + t) % M) (s := Finset.range M) (fun a ha b hb hab => hinj ha hb hab)
      rw [← hsum_img, hbij]
      rw [← Finset.card_filter]
      have hfilt : (Finset.range M).filter (· < r) = Finset.range r := by
        ext y; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]
    rw [Finset.sum_congr rfl hinner]
    simp [hS_card]
  -- Pick `t < M` attaining at least the average.
  obtain ⟨t, ht_mem, ht_max⟩ :=
    Finset.exists_max_image (Finset.range M)
      (fun t => ((S.image (shiftMod M t)).filter (· ≤ r)).card)
      ⟨0, Finset.mem_range.mpr hM_pos⟩
  let St := S.image (shiftMod M t)
  have hSt_sub : St ⊆ Finset.Icc 1 M := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact shiftMod_mem_Icc hM_pos
  have hSt_card : St.card = p - 1 := by
    rw [Finset.card_image_of_injOn (shiftMod_injOn hS_sub), hS_card]
  have hSt_sid : IsModSidon M St := isModSidon_shiftMod hS_sid
  let S₁ := St.filter (· ≤ r)
  set c₁ := S₁.card
  have hc₁_le : c₁ ≤ p - 1 := by
    calc c₁ ≤ St.card := Finset.card_filter_le _ _
      _ = p - 1 := hSt_card
  have hc₁_ge : (p - 1) * r ≤ M * c₁ := by
    calc (p - 1) * r
        = ∑ u ∈ Finset.range M, ((S.image (shiftMod M u)).filter (· ≤ r)).card := hsum_avg.symm
      _ ≤ ∑ _u ∈ Finset.range M, c₁ := Finset.sum_le_sum fun u hu => ht_max u hu
      _ = M * c₁ := by simp
  -- Multi-shift encoding: `choices s = K + 2` if `s ≤ r`, else `K + 1`.
  let choices : ℕ → ℕ := fun s => if s ≤ r then K + 2 else K + 1
  let Code := ∀ s : St, Fin (choices s.val)
  let encode : Code → Finset ℕ := fun φ =>
    (Finset.univ.filter (fun s : St => 0 < (φ s).val)).image
      (fun s : St => s.val + ((φ s).val - 1) * M)
  have henc_mem : ∀ φ : Code, encode φ ∈ sidonSubsets N := by
    intro φ
    simp only [sidonSubsets, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      rw [Finset.mem_filter] at hs
      have hsIcc := Finset.mem_Icc.mp (hSt_sub s.property)
      rw [Finset.mem_Icc]
      refine ⟨by omega, ?_⟩
      have hlt := (φ s).isLt
      dsimp [choices] at hlt
      split_ifs at hlt with hsr
      · have hj : (φ s).val - 1 ≤ K := by omega
        calc s.val + ((φ s).val - 1) * M ≤ r + K * M := by
              nlinarith
          _ = N := by omega
      · have hj : (φ s).val - 1 + 1 ≤ K := by omega
        calc s.val + ((φ s).val - 1) * M ≤ M + ((φ s).val - 1) * M := by omega
          _ = ((φ s).val - 1 + 1) * M := by ring
          _ ≤ K * M := Nat.mul_le_mul_right M hj
          _ ≤ N := by omega
    · -- Prove `IsSidon (encode φ)`
      intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hsum
      rcases Finset.mem_image.mp hx₁ with ⟨s₁, hs₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨s₂, hs₂, rfl⟩
      rcases Finset.mem_image.mp hx₃ with ⟨s₃, hs₃, rfl⟩
      rcases Finset.mem_image.mp hx₄ with ⟨s₄, hs₄, rfl⟩
      have hmod : (s₁.val + s₂.val) % M = (s₃.val + s₄.val) % M := by
        have h1 : (s₁.val + ((φ s₁).val - 1) * M) + (s₂.val + ((φ s₂).val - 1) * M) ≡
            s₁.val + s₂.val [MOD M] := by
          have : (s₁.val + ((φ s₁).val - 1) * M) + (s₂.val + ((φ s₂).val - 1) * M) =
              (s₁.val + s₂.val) + (((φ s₁).val - 1) + ((φ s₂).val - 1)) * M := by ring
          rw [this]
          exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left M _))
        have h2 : (s₃.val + ((φ s₃).val - 1) * M) + (s₄.val + ((φ s₄).val - 1) * M) ≡
            s₃.val + s₄.val [MOD M] := by
          have : (s₃.val + ((φ s₃).val - 1) * M) + (s₄.val + ((φ s₄).val - 1) * M) =
              (s₃.val + s₄.val) + (((φ s₃).val - 1) + ((φ s₄).val - 1)) * M := by ring
          rw [this]
          exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left M _))
        exact h1.symm.trans ((congrArg (· % M) hsum).trans h2)
      rcases hSt_sid s₁.val s₁.property s₂.val s₂.property s₃.val s₃.property s₄.val s₄.property hmod with
        ⟨h13, h24⟩ | ⟨h14, h23⟩
      · have hs13 : s₁ = s₃ := Subtype.ext h13
        have hs24 : s₂ = s₄ := Subtype.ext h24
        subst hs13; subst hs24
        left; exact ⟨rfl, rfl⟩
      · have hs14 : s₁ = s₄ := Subtype.ext h14
        have hs23 : s₂ = s₃ := Subtype.ext h23
        subst hs14; subst hs23
        right; exact ⟨rfl, rfl⟩
  have henc_inj : Function.Injective encode := by
    intro φ ψ heq
    funext s
    ext
    have hmod_unique : ∀ (u v : St), u.val ≡ v.val [MOD M] → u = v := by
      intro u v huv
      have hu := Finset.mem_Icc.mp (hSt_sub u.property)
      have hv := Finset.mem_Icc.mp (hSt_sub v.property)
      have hsub1 : u.val - 1 ≡ v.val - 1 [MOD M] := by
        have : (u.val - 1) + 1 ≡ (v.val - 1) + 1 [MOD M] := by
          rwa [Nat.sub_add_cancel hu.1, Nat.sub_add_cancel hv.1]
        exact Nat.ModEq.add_right_cancel' 1 this
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsub1
      exact Subtype.ext (by omega)
    by_cases hφ0 : (φ s).val = 0
    · by_cases hψ0 : (ψ s).val = 0
      · omega
      · exfalso
        have hmem : s.val + ((ψ s).val - 1) * M ∈ encode ψ := by
          refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
        rw [← heq] at hmem
        rcases Finset.mem_image.mp hmem with ⟨u, hu, hu_eq⟩
        rw [Finset.mem_filter] at hu
        have huv : u.val ≡ s.val [MOD M] := by
          have h1 : u.val + ((φ u).val - 1) * M ≡ u.val [MOD M] :=
            Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left M _))
          have h2 : s.val + ((ψ s).val - 1) * M ≡ s.val [MOD M] :=
            Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left M _))
          exact h1.symm.trans ((congrArg (· % M) hu_eq).trans h2)
        have hus : u = s := hmod_unique u s huv
        subst hus
        omega
    · have hmem : s.val + ((φ s).val - 1) * M ∈ encode φ := by
        refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
      rw [heq] at hmem
      rcases Finset.mem_image.mp hmem with ⟨u, hu, hu_eq⟩
      rw [Finset.mem_filter] at hu
      have huv : u.val ≡ s.val [MOD M] := by
        have h1 : u.val + ((ψ u).val - 1) * M ≡ u.val [MOD M] :=
          Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left M _))
        have h2 : s.val + ((φ s).val - 1) * M ≡ s.val [MOD M] :=
          Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left M _))
        exact h1.symm.trans ((congrArg (· % M) hu_eq).trans h2)
      have hus : u = s := hmod_unique u s huv
      rw [hus] at hu_eq hu
      have hmul : ((ψ s).val - 1) * M = ((φ s).val - 1) * M := by omega
      have hsub_eq : (ψ s).val - 1 = (φ s).val - 1 := Nat.eq_of_mul_eq_mul_right hM_pos hmul
      omega
  have hcard_le : Fintype.card Code ≤ sidonCount N := by
    have hsub_img : Finset.univ.image encode ⊆ sidonSubsets N := by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨φ, _, rfl⟩
      exact henc_mem φ
    calc Fintype.card Code
        = (Finset.univ : Finset Code).card := rfl
      _ = (Finset.univ.image encode).card := (Finset.card_image_of_injective _ henc_inj).symm
      _ ≤ (sidonSubsets N).card := Finset.card_le_card hsub_img
  have hcard_code : Fintype.card Code = (K + 2) ^ c₁ * (K + 1) ^ (p - 1 - c₁) := by
    simp only [Code, Fintype.card_pi, Fintype.card_fin]
    have hprod_eq : ∏ s : St, choices s.val = ∏ s ∈ St, choices s := by
      exact Finset.prod_attach St choices
    rw [hprod_eq]
    rw [← Finset.prod_filter_mul_prod_filter_not St (· ≤ r) choices]
    have h1 : ∏ s ∈ St.filter (· ≤ r), choices s = (K + 2) ^ c₁ := by
      calc ∏ s ∈ St.filter (· ≤ r), choices s
          = ∏ _s ∈ St.filter (· ≤ r), (K + 2) :=
            Finset.prod_congr rfl fun s hs => by simp [choices, (Finset.mem_filter.mp hs).2]
        _ = (K + 2) ^ c₁ := by simp [S₁, c₁]
    have h2 : ∏ s ∈ St.filter (fun s => ¬ s ≤ r), choices s = (K + 1) ^ (p - 1 - c₁) := by
      have hc2 : (St.filter (fun s => ¬ s ≤ r)).card = p - 1 - c₁ := by
        have htot := Finset.card_filter_add_card_filter_not (s := St) (p := (· ≤ r))
        rw [hSt_card] at htot
        dsimp [S₁, c₁] at *
        omega
      calc ∏ s ∈ St.filter (fun s => ¬ s ≤ r), choices s
          = ∏ _s ∈ St.filter (fun s => ¬ s ≤ r), (K + 1) :=
            Finset.prod_congr rfl fun s hs => by simp [choices, (Finset.mem_filter.mp hs).2]
        _ = (K + 1) ^ (p - 1 - c₁) := by rw [Finset.prod_const, hc2]
    rw [h1, h2]
  exact ⟨c₁, hc₁_le, hc₁_ge, hcard_code ▸ hcard_le⟩

/-! ### Part 4: Finite-case real log inequality and exponential lower bound -/

/-- Helper: if `2 ^ a ≤ n ^ 50`, then `(a : ℝ) / 50 * Real.log 2 ≤ Real.log n`. -/
private lemma log_ge_of_pow_le {a n : ℕ} (hpow : 2 ^ a ≤ n ^ 50) :
    ((a : ℝ) / 50) * Real.log 2 ≤ Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra h
    have hn0 : n = 0 := by
      have : (n : ℝ) ≤ 0 := not_lt.mp h
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    subst hn0
    simp at hpow
  have hreal : (2 : ℝ) ^ a ≤ (n : ℝ) ^ 50 := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  have h1 : 0 < x - y := by linarith
  have h2 : 0 < x + y := by linarith
  nlinarith

/-- Standalone helper verifying the two endpoint log bounds from integer power inequalities. -/
private lemma endpoint_log_check {K a₀ a₁ : ℕ} (hKpos_nat : 1 ≤ K)
    (hsq0 : 40401 * K ≤ 16 * a₀ ^ 2)
    (hpow0 : 2 ^ a₀ ≤ (K + 1) ^ 50)
    (hsq1 : 40401 * (4 * K * (K + 1) + 1) ≤ 64 * K * a₁ ^ 2)
    (hpow1 : 2 ^ a₁ ≤ (K + 2) ^ 50) :
    (201 : ℝ) / 200 * Real.log 2 * Real.sqrt K ≤ Real.log ((K : ℝ) + 1) ∧
    (201 : ℝ) / 200 * Real.log 2 * (Real.sqrt K + 1 / (2 * Real.sqrt K)) ≤ Real.log ((K : ℝ) + 2) := by
  have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKpos
  constructor
  · have h1 : (201 : ℝ) / 200 * Real.sqrt K ≤ (a₀ : ℝ) / 50 := by
      have hsq : ((201 : ℝ) / 200 * Real.sqrt K) ^ 2 ≤ ((a₀ : ℝ) / 50) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hKpos)]
        have hreal : (40401 : ℝ) * (K : ℝ) ≤ 16 * (a₀ : ℝ) ^ 2 := by exact_mod_cast hsq0
        linarith
      exact le_of_sq_le_sq_nonneg (div_nonneg (Nat.cast_nonneg a₀) (by norm_num)) hsq
    have h2 := log_ge_of_pow_le hpow0
    rw [Nat.cast_add, Nat.cast_one] at h2
    calc (201 : ℝ) / 200 * Real.log 2 * Real.sqrt K
        = ((201 : ℝ) / 200 * Real.sqrt K) * Real.log 2 := by ring
      _ ≤ ((a₀ : ℝ) / 50) * Real.log 2 := mul_le_mul_of_nonneg_right h1 hlog2_pos
      _ ≤ Real.log ((K : ℝ) + 1) := h2
  · have h1 : (201 : ℝ) / 200 * (Real.sqrt K + 1 / (2 * Real.sqrt K)) ≤ (a₁ : ℝ) / 50 := by
      have hsq : ((201 : ℝ) / 200 * (Real.sqrt K + 1 / (2 * Real.sqrt K))) ^ 2 ≤ ((a₁ : ℝ) / 50) ^ 2 := by
        have hexp : (Real.sqrt K + 1 / (2 * Real.sqrt K)) ^ 2 =
            (4 * (K : ℝ) * ((K : ℝ) + 1) + 1) / (4 * (K : ℝ)) := by
          field_simp
          rw [Real.sq_sqrt (le_of_lt hKpos)]
          ring
        rw [mul_pow, hexp]
        have hreal : (40401 : ℝ) * (4 * (K : ℝ) * ((K : ℝ) + 1) + 1) ≤ 64 * (K : ℝ) * (a₁ : ℝ) ^ 2 := by
          exact_mod_cast hsq1
        have hdiv : (201 / 200 : ℝ) ^ 2 * ((4 * (K : ℝ) * ((K : ℝ) + 1) + 1) / (4 * (K : ℝ))) =
            (40401 * (4 * (K : ℝ) * ((K : ℝ) + 1) + 1)) / (160000 * (K : ℝ)) := by ring
        rw [hdiv, div_le_iff₀ (mul_pos (by norm_num) hKpos)]
        linarith
      exact le_of_sq_le_sq_nonneg (div_nonneg (Nat.cast_nonneg a₁) (by norm_num)) hsq
    have h2 := log_ge_of_pow_le hpow1
    rw [Nat.cast_add, Nat.cast_ofNat] at h2
    calc (201 : ℝ) / 200 * Real.log 2 * (Real.sqrt K + 1 / (2 * Real.sqrt K))
        = ((201 : ℝ) / 200 * (Real.sqrt K + 1 / (2 * Real.sqrt K))) * Real.log 2 := by ring
      _ ≤ ((a₁ : ℝ) / 50) * Real.log 2 := mul_le_mul_of_nonneg_right h1 hlog2_pos
      _ ≤ Real.log ((K : ℝ) + 2) := h2

/-- For every `K ∈ {4, ..., 16}`, both endpoints of the linear majorant
`√(K + θ) ≤ √K + θ / (2√K)` satisfy the `201/200` log-ratio inequality. -/
private lemma endpoint_log_bounds {K : ℕ} (hK4 : 4 ≤ K) (hK16 : K ≤ 16) :
    (201 : ℝ) / 200 * Real.log 2 * Real.sqrt K ≤ Real.log ((K : ℝ) + 1) ∧
    (201 : ℝ) / 200 * Real.log 2 * (Real.sqrt K + 1 / (2 * Real.sqrt K)) ≤ Real.log ((K : ℝ) + 2) := by
  interval_cases K
  · exact endpoint_log_check (by omega) (a₀ := 101) (a₁ := 114) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact endpoint_log_check (by omega) (a₀ := 113) (a₁ := 124) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact endpoint_log_check (by omega) (a₀ := 124) (a₁ := 134) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact endpoint_log_check (by omega) (a₀ := 133) (a₁ := 143) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact endpoint_log_check (by omega) (a₀ := 143) (a₁ := 152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact endpoint_log_check (by omega) (a₀ := 151) (a₁ := 160) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact endpoint_log_check (by omega) (a₀ := 159) (a₁ := 167) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact endpoint_log_check (by omega) (a₀ := 167) (a₁ := 175) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact endpoint_log_check (by omega) (a₀ := 175) (a₁ := 182) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact endpoint_log_check (by omega) (a₀ := 182) (a₁ := 189) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact endpoint_log_check (by omega) (a₀ := 189) (a₁ := 195) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact endpoint_log_check (by omega) (a₀ := 195) (a₁ := 202) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact endpoint_log_check (by omega) (a₀ := 201) (a₁ := 208) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exponential lower bound on the number of Sidon subsets of `{1, ..., N}`:
for all `N ≥ 10000`, `A(N) ≥ 2 ^ ((201 / 200) * √N - 5)`. -/
theorem sidon_count_exponential_lower {N : ℕ} (hN : 10000 ≤ N) :
    (2 : ℝ) ^ ((201 : ℝ) / 200 * Real.sqrt N - 5) ≤ (sidonCount N : ℝ) := by
  set m := Nat.sqrt N / 4
  have hsqrt_ge : 100 ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt]; omega
  have hm_ge : 25 ≤ m := by dsimp [m]; omega
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hp_ge : 26 ≤ p := by omega
  set M := p * (p - 1)
  have hM_pos : 0 < M := Nat.mul_pos hp.pos (by omega)
  -- Check `4 * M ≤ N` and `N < 17 * M` so `K = N / M ∈ {4, ..., 16}`.
  have h4M_le : 4 * M ≤ N := by
    have h2m_le : 2 * m ≤ Nat.sqrt N / 2 := by dsimp [m]; omega
    have hp_sq : 4 * p ^ 2 ≤ N := by
      have : 2 * p ≤ Nat.sqrt N := by omega
      have hsq : (2 * p) ^ 2 ≤ (Nat.sqrt N) ^ 2 := Nat.pow_le_pow_left this 2
      have hsqN : (Nat.sqrt N) ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
      nlinarith
    have hM_lt : M ≤ p ^ 2 := by
      dsimp [M]; rw [sq]; exact Nat.mul_le_mul_left p (Nat.sub_le p 1)
    omega
  have hN_lt_17M : N < 17 * M := by
    -- `p ≥ m + 1` and `4 * (m + 1) ≥ Nat.sqrt N + 1`, so `4 * p ≥ Nat.sqrt N + 1`,
    -- hence `16 * p ^ 2 > N`. Moreover `p ≥ 26` gives `17 * p * (p - 1) ≥ 16 * p ^ 2`.
    have h4p : Nat.sqrt N + 1 ≤ 4 * p := by dsimp [m] at *; omega
    have hsqN : N < (Nat.sqrt N + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt N
    have h16p2 : N < 16 * p ^ 2 := by
      calc N < (Nat.sqrt N + 1) ^ 2 := hsqN
        _ ≤ (4 * p) ^ 2 := Nat.pow_le_pow_left h4p 2
        _ = 16 * p ^ 2 := by ring
    have h17M : 16 * p ^ 2 ≤ 17 * M := by
      dsimp [M]
      have : p * (p - 1) + p = p * p := by
        calc p * (p - 1) + p = p * (p - 1 + 1) := by ring
          _ = p * p := by rw [Nat.sub_add_cancel (by omega)]
      nlinarith
    omega
  set K := N / M
  set r := N % M
  have hK4 : 4 ≤ K := by
    dsimp [K]
    exact (Nat.le_div_iff_mul_le hM_pos).mpr (by omega)
  have hK16 : K ≤ 16 := by
    dsimp [K]
    have hlt : N / M < 17 := (Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega)
    omega
  obtain ⟨c₁, hc₁_le, hc₁_ge, hcount_nat⟩ := sidon_count_from_prime (N := N) hp
  -- Switch to `Real.log` and apply `endpoint_log_bounds`.
  set θ : ℝ := (r : ℝ) / (M : ℝ)
  have hM_r_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hθ_nonneg : 0 ≤ θ := by positivity
  have hθ_le : θ ≤ 1 := by
    rw [div_le_one hM_r_pos]
    exact_mod_cast le_of_lt (Nat.mod_lt N hM_pos)
  have hN_div_M : (N : ℝ) / (M : ℝ) = (K : ℝ) + θ := by
    have hnat : K * M + r = N := by simpa [K, r, mul_comm] using Nat.div_add_mod N M
    have hreal : (K : ℝ) * (M : ℝ) + (r : ℝ) = (N : ℝ) := by exact_mod_cast hnat
    dsimp [θ]
    field_simp
    linarith
  have hKθ_pos : 0 < (K : ℝ) + θ := by positivity
  -- Linear majorant: `√(K + θ) ≤ √K + θ / (2 √K)`
  have hsqrt_Kθ_le : Real.sqrt ((K : ℝ) + θ) ≤ Real.sqrt K + θ / (2 * Real.sqrt K) := by
    have hsqK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr (by positivity)
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 : (Real.sqrt K + θ / (2 * Real.sqrt K)) ^ 2 =
        (K : ℝ) + θ + (θ / (2 * Real.sqrt K)) ^ 2 := by
      have hsq : Real.sqrt K ^ 2 = (K : ℝ) := Real.sq_sqrt (by positivity)
      have hcross : 2 * Real.sqrt K * (θ / (2 * Real.sqrt K)) = θ := by field_simp
      calc (Real.sqrt K + θ / (2 * Real.sqrt K)) ^ 2
          = Real.sqrt K ^ 2 + 2 * Real.sqrt K * (θ / (2 * Real.sqrt K)) + (θ / (2 * Real.sqrt K)) ^ 2 := by ring
        _ = (K : ℝ) + θ + (θ / (2 * Real.sqrt K)) ^ 2 := by rw [hsq, hcross]
    rw [h1]
    nlinarith [sq_nonneg (θ / (2 * Real.sqrt K))]
  -- Convex combination of endpoint bounds
  obtain ⟨hE0, hE1⟩ := endpoint_log_bounds hK4 hK16
  have hlin : (201 : ℝ) / 200 * Real.log 2 * Real.sqrt ((K : ℝ) + θ) ≤
      (1 - θ) * Real.log ((K : ℝ) + 1) + θ * Real.log ((K : ℝ) + 2) := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hstep1 : (201 : ℝ) / 200 * Real.log 2 * Real.sqrt ((K : ℝ) + θ) ≤
        (201 : ℝ) / 200 * Real.log 2 * (Real.sqrt K + θ / (2 * Real.sqrt K)) := by
      nlinarith
    have hstep2 : (201 : ℝ) / 200 * Real.log 2 * (Real.sqrt K + θ / (2 * Real.sqrt K)) =
        (1 - θ) * ((201 : ℝ) / 200 * Real.log 2 * Real.sqrt K) +
        θ * ((201 : ℝ) / 200 * Real.log 2 * (Real.sqrt K + 1 / (2 * Real.sqrt K))) := by ring
    rw [hstep2] at hstep1
    nlinarith
  -- Compare `c₁ / (p - 1) ≥ θ`
  have hc1_ge_r : ((p - 1 : ℕ) : ℝ) * θ ≤ (c₁ : ℝ) := by
    dsimp [θ]
    rw [mul_div_assoc', div_le_iff₀ hM_r_pos]
    have : ((p - 1 : ℕ) : ℝ) * (r : ℝ) ≤ (M : ℝ) * (c₁ : ℝ) := by exact_mod_cast hc₁_ge
    linarith
  have hlog_step : (1 - θ) * Real.log ((K : ℝ) + 1) + θ * Real.log ((K : ℝ) + 2) ≤
      (((c₁ : ℝ) * Real.log ((K : ℝ) + 2) + (((p - 1 - c₁ : ℕ) : ℝ)) * Real.log ((K : ℝ) + 1)) /
        ((p - 1 : ℕ) : ℝ)) := by
    have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      have : 1 ≤ p - 1 := by omega
      exact_mod_cast this
    rw [le_div_iff₀ hpm1_pos]
    have hc2_cast : ((p - 1 - c₁ : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) - (c₁ : ℝ) := by
      rw [Nat.cast_sub hc₁_le]
    rw [hc2_cast]
    have hlog_mono : Real.log ((K : ℝ) + 1) ≤ Real.log ((K : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    nlinarith
  -- Multiply by `(p - 1) ≥ √M - 1`
  have hpm1_ge : Real.sqrt M - 1 ≤ ((p - 1 : ℕ) : ℝ) := by
    have hM_le_p2 : (M : ℝ) ≤ (p : ℝ) ^ 2 := by
      have : M ≤ p ^ 2 := by dsimp [M]; rw [sq]; exact Nat.mul_le_mul_left p (Nat.sub_le p 1)
      exact_mod_cast this
    have hsqrtM_le : Real.sqrt M ≤ (p : ℝ) := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, hM_le_p2⟩
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
    linarith
  have hsqrtM_mul : Real.sqrt M * Real.sqrt ((K : ℝ) + θ) = Real.sqrt N := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    rw [← hN_div_M]
    field_simp
  have hKθ_le_17 : (K : ℝ) + θ ≤ 17 := by
    have hK_le : (K : ℝ) ≤ 16 := by exact_mod_cast hK16
    linarith
  have hsqrt_Kθ_le_5 : (201 : ℝ) / 200 * Real.sqrt ((K : ℝ) + θ) ≤ 5 := by
    have hsq : ((201 : ℝ) / 200 * Real.sqrt ((K : ℝ) + θ)) ^ 2 ≤ 5 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hKθ_pos)]
      linarith
    nlinarith [Real.sqrt_nonneg ((K : ℝ) + θ)]
  have hcount_pos : (0 : ℝ) < (sidonCount N : ℝ) := by
    have h1 : 1 ≤ sidonCount N := by
      have h0 : 0 < (K + 2) ^ c₁ * (K + 1) ^ (p - 1 - c₁) := by positivity
      exact le_trans h0 hcount_nat
    exact_mod_cast h1
  have hlog_count :
      (c₁ : ℝ) * Real.log ((K : ℝ) + 2) + ((p - 1 - c₁ : ℕ) : ℝ) * Real.log ((K : ℝ) + 1) ≤
      Real.log (sidonCount N : ℝ) := by
    have hreal : ((K + 2 : ℕ) : ℝ) ^ c₁ * ((K + 1 : ℕ) : ℝ) ^ (p - 1 - c₁) ≤ (sidonCount N : ℝ) := by
      exact_mod_cast hcount_nat
    have hlog := Real.log_le_log (by positivity) hreal
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    exact hlog
  have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have : 1 ≤ p - 1 := by omega
    exact_mod_cast this
  have hlog_lhs_le : ((201 : ℝ) / 200 * Real.sqrt N - 5) * Real.log 2 ≤ Real.log (sidonCount N : ℝ) := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1 : ((p - 1 : ℕ) : ℝ) * ((201 : ℝ) / 200 * Real.log 2 * Real.sqrt ((K : ℝ) + θ)) ≤
        Real.log (sidonCount N : ℝ) := by
      have hmid := mul_le_mul_of_nonneg_left (hlin.trans hlog_step) (le_of_lt hpm1_pos)
      rw [mul_div_cancel₀ _ (ne_of_gt hpm1_pos)] at hmid
      exact hmid.trans hlog_count
    have h2 : (Real.sqrt M - 1) * ((201 : ℝ) / 200 * Real.log 2 * Real.sqrt ((K : ℝ) + θ)) ≤
        ((p - 1 : ℕ) : ℝ) * ((201 : ℝ) / 200 * Real.log 2 * Real.sqrt ((K : ℝ) + θ)) := by
      apply mul_le_mul_of_nonneg_right hpm1_ge
      positivity
    have h3 : (Real.sqrt M - 1) * ((201 : ℝ) / 200 * Real.log 2 * Real.sqrt ((K : ℝ) + θ)) =
        ((201 : ℝ) / 200 * Real.sqrt N - (201 : ℝ) / 200 * Real.sqrt ((K : ℝ) + θ)) * Real.log 2 := by
      calc (Real.sqrt M - 1) * ((201 : ℝ) / 200 * Real.log 2 * Real.sqrt ((K : ℝ) + θ))
          = ((201 : ℝ) / 200 * (Real.sqrt M * Real.sqrt ((K : ℝ) + θ)) -
              (201 : ℝ) / 200 * Real.sqrt ((K : ℝ) + θ)) * Real.log 2 := by ring
        _ = ((201 : ℝ) / 200 * Real.sqrt N - (201 : ℝ) / 200 * Real.sqrt ((K : ℝ) + θ)) * Real.log 2 := by
            rw [hsqrtM_mul]
    have h4 : ((201 : ℝ) / 200 * Real.sqrt N - 5) * Real.log 2 ≤
        ((201 : ℝ) / 200 * Real.sqrt N - (201 : ℝ) / 200 * Real.sqrt ((K : ℝ) + θ)) * Real.log 2 := by
      nlinarith
    linarith
  -- Exponentiate both sides using `Real.rpow_def_of_pos`.
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [← Real.exp_log hcount_pos]
  apply Real.exp_le_exp.mpr
  linarith

/-! ### Part 5: Main Theorem — Erdős Problem #861 (`JSP-000714`) -/

/-- **Erdős Problem #861 (Cameron–Erdős 1990 / Saxton–Thomason 2015–2016, JSP-000714)**:
Let `f(N)` be the maximum size of a Sidon subset of `{1, ..., N}` and `A(N)` be the number
of Sidon subsets of `{1, ..., N}`. Then:
1. `A(N) / 2^{f(N)} → +∞` as `N → ∞`; and
2. It is **false** that `A(N) = 2^{(1 + o(1)) f(N)}`, in the strong form that there exists
   `c > 0` such that `A(N) ≥ 2^{(1 + c) f(N)}` for all sufficiently large `N` (hence
   `¬ ∀ ε > 0, ∀ᶠ N in atTop, A(N) ≤ 2^{(1 + ε) f(N)}`). -/
theorem erdos_861 :
    Tendsto (fun N : ℕ => (sidonCount N : ℝ) / (2 : ℝ) ^ (maxSidonSize N)) atTop atTop ∧
    ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
        (sidonCount N : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * (maxSidonSize N : ℝ))) := by
  -- For `N ≥ 10^12`, `N^{1/4} ≥ 1000`, so `√N = (N^{1/4})^2 ≥ 1000 * N^{1/4}` and
  -- `f(N) ≤ (1 + 1/500) √N`, while `A(N) ≥ 2^{(201/200) √N - 5}`.
  have hmain_ineq : ∀ N : ℕ, 10 ^ 12 ≤ N →
      (2 : ℝ) ^ ((1 : ℝ) / 400 * Real.sqrt N) ≤
        (sidonCount N : ℝ) / (2 : ℝ) ^ (maxSidonSize N) ∧
      (2 : ℝ) ^ ((1 + (1 : ℝ) / 1000) * (maxSidonSize N : ℝ)) < (sidonCount N : ℝ) := by
    intro N hN
    have hN10k : 10000 ≤ N := by omega
    have hlow := sidon_count_exponential_lower hN10k
    have hup := maxSidonSize_le N
    have hN_r : (10 : ℝ) ^ 12 ≤ (N : ℝ) := by exact_mod_cast hN
    have hq_ge : (1000 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : (1000 : ℝ) = ((10 : ℝ) ^ (12 : ℝ)) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
        norm_num
      rw [h1]
      apply Real.rpow_le_rpow (by positivity)
      · simpa [Real.rpow_natCast] using hN_r
      · norm_num
    have hsq_eq : Real.sqrt N = (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : (0 : ℝ) < N)]
      norm_num
    have hsq_ge_q : 1000 * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt N := by
      rw [hsq_eq]; nlinarith
    have hsq_ge_106 : (1000000 : ℝ) ≤ Real.sqrt N := by nlinarith
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (maxSidonSize N) := by positivity
    constructor
    · -- Part 1: `(sidonCount N) / 2^{f(N)} ≥ 2^{(1/400) √N}`
      rw [le_div_iff₀ h2pow_pos]
      have hrpow_nat : (2 : ℝ) ^ (maxSidonSize N) = (2 : ℝ) ^ (maxSidonSize N : ℝ) :=
        (Real.rpow_natCast (2 : ℝ) (maxSidonSize N)).symm
      rw [hrpow_nat, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      refine le_trans ?_ hlow
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      linarith
    · -- Part 2: `2^{(1 + 1/1000) f(N)} < sidonCount N`
      refine lt_of_lt_of_le ?_ hlow
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      linarith
  constructor
  · -- Tendsto to `atTop`
    rw [tendsto_atTop_atTop]
    intro B
    -- Pick `N₀ ≥ 10^12` large enough that `2^{(1/400) √N} ≥ B`
    obtain ⟨M, hM⟩ := exists_nat_gt B
    refine ⟨max (10 ^ 12) ((400 * M) ^ 2), fun N hN => ?_⟩
    have hN1 : 10 ^ 12 ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : (400 * M) ^ 2 ≤ N := le_trans (le_max_right _ _) hN
    have hsq : (400 * M : ℝ) ≤ Real.sqrt N := by
      rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
      exact_mod_cast hN2
    have hM_le : (M : ℝ) ≤ (1 : ℝ) / 400 * Real.sqrt N := by linarith
    have h2_ge : (M : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 400 * Real.sqrt N) := by
      calc (M : ℝ) ≤ (2 : ℝ) ^ M := by
            exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := M))
        _ = (2 : ℝ) ^ (M : ℝ) := (Real.rpow_natCast 2 M).symm
        _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 400 * Real.sqrt N) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hM_le
    exact le_trans (le_of_lt hM) (le_trans h2_ge (hmain_ineq N hN1).1)
  · -- Disproof of `A(N) = 2^{(1 + o(1)) f(N)}`
    intro hcontra
    have hev := hcontra ((1 : ℝ) / 1000) (by norm_num)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    set N := max N₀ (10 ^ 12)
    have hle := hN₀ N (le_max_left _ _)
    have hlt := (hmain_ineq N (le_max_right _ _)).2
    linarith

end JSP000714
