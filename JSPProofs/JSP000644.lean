import Mathlib

/-!
# JSP-000644 (Erdős Problem #784): Small Sieve for Composite Moduli (Ruzsa 1982)

For a real budget `C > 0` and integer `N ≥ 1`, let `H_C(N) = smallSieveMin N C` denote the minimum
over all subsets `A ⊆ {2, …, N}` with `∑_{a ∈ A} 1/a ≤ C` of the number of unsieved integers
`#{m ∈ {1, …, N} : ∀ a ∈ A, ¬ (a ∣ m)}`.

Erdős (1972, 1973, 1980) asked whether for every `C > 0` there exists `c > 0` such that
`H_C(N) ≫ N / (log N)^c` for all large `N`.

Ruzsa (1982, *On the small sieve. II. Sifting by composite numbers*, J. Number Theory 14, 260–268)
completely resolved this question across all regimes:
- For `0 < C < 1`: `H_C(N) ≥ (1 - C) N` (trivial union bound, positive answer).
- For `C = 1`: `H_1(N) ≫ N / log N` (positive answer with exponent `c = 1`).
- For `C > 1`: `lim_{N → ∞} log(H_C(N)) / log N = exp(1 - C) < 1`, so `H_C(N) = N^{exp(1 - C) + o(1)}`,
  disproving Erdős's `N / (log N)^c` lower bound for every `C > 1`!

## Proof overview (self-contained, complete, standard axioms only)

1. **Elementary Chebyshev & Mertens estimates (Part 1):**
   - `prod_primes_Ioc_le_four_pow`: `∏_{n < p ≤ 2n} p ≤ 4^n` via `Nat.choose (2n) n` and
     `Nat.choose (2m+1) m`, giving Chebyshev's `∑_{p ≤ n} log p ≤ 2 n log 2`.
   - `legendre_factorization` + `chebyshev_sum_log_div_prime`: Legendre's formula +
     `n log n - n ≤ log(n!) ≤ n log n` yields Mertens' First Theorem
     `|∑_{p ≤ n} (log p) / p - log n| ≤ 8`.
   - `mertens_second_diff`: Abel partial summation yields Mertens' Second Theorem in difference form
     `|∑_{a < p ≤ b} 1/p - log(log b / log a)| ≤ C₁ / log a` (for `2 ≤ a ≤ b`), plus the Euler
     product lower bound `∏_{p ≤ T} (1 - 1/p) ≥ c / log T`.
2. **Schinzel–Szekeres extremal set `B(y)` and density zero of `A(y)` (Part 2):**
   - For `F(n) = max {d * minFac d : d ∣ n, d ≥ 2}`, define `A(y) = {n ≤ y : F(n) ≤ y}` and
     `B(y) = {2 ≤ n ≤ y : F(n) > y, ∀ d ∣ n, d < n → F(d) ≤ y}`.
   - `ssB_lcm_gt`: distinct `m, n ∈ B(y)` satisfy `lcm(m, n) > y`, partitioning `{1..y}` into `A(y)`
     and disjoint multiples of `B(y)`.
   - `ssA_density_zero`: independent multi-scale CRT construction over scales `T₁ ≪ T₂ ≪ … ≪ T_k`
     proves `|A(y)| / y → 0`, yielding `recipSum (B(y)) ≤ 1 + o(1)`.
3. **Complete three-regime resolution `erdos_784` (Part 3):**
   - `smallSieve_lt_one` (`0 < C < 1`), `smallSieve_lower_bound` (`C ≥ 1`, Ruzsa's lower bound
     `H_C(N) ≥ c N^{exp(1 - C)} / log N`), `smallSieve_upper_bound` (`C > 1`, using
     `B(y) ∪ {p prime : y < p ≤ N}`), and `erdos_784`.
-/

namespace JSP000644

open scoped BigOperators
open Finset

/-! ### Core definitions -/

/-- Number of integers in `{1, …, N}` not divisible by any element of `A`. -/
def unsievedCount (N : ℕ) (A : Finset ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun m => ∀ a ∈ A, ¬ a ∣ m)).card

/-- Reciprocal sum `∑_{a ∈ A} 1 / a`. -/
noncomputable def recipSum (A : Finset ℕ) : ℝ :=
  ∑ a ∈ A, (1 : ℝ) / (a : ℝ)

/-- `H_C(N)`: minimum number of unsieved integers in `{1, …, N}` over all subsets
`A ⊆ {2, …, N}` with reciprocal sum `≤ C`. -/
noncomputable def smallSieveMin (N : ℕ) (C : ℝ) : ℕ :=
  sInf {k : ℕ | ∃ A : Finset ℕ, (∀ a ∈ A, 2 ≤ a ∧ a ≤ N) ∧ recipSum A ≤ C ∧ unsievedCount N A = k}

lemma smallSieveMin_set_nonempty (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ({k : ℕ | ∃ A : Finset ℕ, (∀ a ∈ A, 2 ≤ a ∧ a ≤ N) ∧ recipSum A ≤ C ∧ unsievedCount N A = k}).Nonempty :=
  ⟨unsievedCount N ∅, ∅, by simp, by simp [recipSum, hC], rfl⟩

lemma smallSieveMin_le {N : ℕ} {C : ℝ} {A : Finset ℕ}
    (hA : ∀ a ∈ A, 2 ≤ a ∧ a ≤ N) (hsum : recipSum A ≤ C) :
    smallSieveMin N C ≤ unsievedCount N A :=
  Nat.sInf_le ⟨A, hA, hsum, rfl⟩

/-! ### Part 1: Elementary Chebyshev & Mertens Estimates -/

private lemma prod_primes_dvd_of_forall_dvd {S : Finset ℕ} {M : ℕ}
    (hP : ∀ p ∈ S, Nat.Prime p) (hdvd : ∀ p ∈ S, p ∣ M) :
    (∏ p ∈ S, p) ∣ M := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : Nat.Prime p := hP p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqP : Nat.Prime q := hP q (Finset.mem_insert_of_mem hq)
      exact (hp.coprime_iff_not_dvd).mpr fun h =>
        hps ((hqP.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
      (ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))
          (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

private lemma choose_two_mul_le_four_pow (n : ℕ) : Nat.choose (2 * n) n ≤ 4 ^ n := by
  have h1 : Nat.choose (2 * n) n ≤ ∑ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose] at h1
  have h2 : 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  omega

private lemma choose_two_mul_succ_le_four_pow (n : ℕ) : Nat.choose (2 * n + 1) n ≤ 4 ^ n := by
  have hsym : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
    rw [← Nat.choose_symm (by omega : n ≤ 2 * n + 1)]
    congr 1; omega
  have h1 : Nat.choose (2 * n + 1) n + Nat.choose (2 * n + 1) (n + 1) ≤
      ∑ k ∈ Finset.range (2 * n + 2), Nat.choose (2 * n + 1) k := by
    have hsub : ({n, n + 1} : Finset ℕ) ⊆ Finset.range (2 * n + 2) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Finset.mem_range.mpr (by omega)
      · rw [Finset.mem_singleton.mp hx1]; exact Finset.mem_range.mpr (by omega)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => Nat.choose (2 * n + 1) k)
      hsub (fun _ _ _ => Nat.zero_le _)
    rwa [Finset.sum_pair (by omega : n ≠ n + 1)] at hle
  rw [hsym, Nat.sum_range_choose] at h1
  have h2 : 2 ^ (2 * n + 1) = 2 * 4 ^ n := by rw [pow_succ', pow_mul]; norm_num
  omega

private lemma prod_primes_Ioc_two_mul_le (n : ℕ) :
    ∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p ≤ 4 ^ n := by
  have hdvd : (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) ∣ Nat.choose (2 * n) n := by
    refine prod_primes_dvd_of_forall_dvd (fun p hp => (Finset.mem_filter.mp hp).2) fun p hp => ?_
    obtain ⟨hmem, hpP⟩ := Finset.mem_filter.mp hp
    obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hmem
    have hfac : Nat.choose (2 * n) n * (n.factorial * n.factorial) = (2 * n).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      have hsub : 2 * n - n = n := by omega
      rw [hsub] at this; linarith
    have hp_dvd_top : p ∣ (2 * n).factorial := hpP.dvd_factorial.mpr hle
    have hp_ndvd_bot : ¬ p ∣ n.factorial := fun h => by
      have := hpP.dvd_factorial.mp h; omega
    have hp_ndvd_sq : ¬ p ∣ (n.factorial * n.factorial) := fun h =>
      (hpP.dvd_mul.mp h).elim hp_ndvd_bot hp_ndvd_bot
    rw [← hfac] at hp_dvd_top
    exact (hpP.dvd_mul.mp hp_dvd_top).resolve_right hp_ndvd_sq
  have hpos : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
  exact (Nat.le_of_dvd hpos hdvd).trans (choose_two_mul_le_four_pow n)

private lemma prod_primes_Ioc_two_mul_succ_le (n : ℕ) :
    ∏ p ∈ (Finset.Ioc (n + 1) (2 * n + 1)).filter Nat.Prime, p ≤ 4 ^ n := by
  have hdvd : (∏ p ∈ (Finset.Ioc (n + 1) (2 * n + 1)).filter Nat.Prime, p) ∣
      Nat.choose (2 * n + 1) n := by
    refine prod_primes_dvd_of_forall_dvd (fun p hp => (Finset.mem_filter.mp hp).2) fun p hp => ?_
    obtain ⟨hmem, hpP⟩ := Finset.mem_filter.mp hp
    obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hmem
    have hfac : Nat.choose (2 * n + 1) n * (n.factorial * (n + 1).factorial) = (2 * n + 1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n + 1 by omega)
      have hsub : 2 * n + 1 - n = n + 1 := by omega
      rw [hsub] at this; linarith
    have hp_dvd_top : p ∣ (2 * n + 1).factorial := hpP.dvd_factorial.mpr hle
    have hp_ndvd_n : ¬ p ∣ n.factorial := fun h => by
      have := hpP.dvd_factorial.mp h; omega
    have hp_ndvd_n1 : ¬ p ∣ (n + 1).factorial := fun h => by
      have := hpP.dvd_factorial.mp h; omega
    have hp_ndvd_bot : ¬ p ∣ (n.factorial * (n + 1).factorial) := fun h =>
      (hpP.dvd_mul.mp h).elim hp_ndvd_n hp_ndvd_n1
    rw [← hfac] at hp_dvd_top
    exact (hpP.dvd_mul.mp hp_dvd_top).resolve_right hp_ndvd_bot
  have hpos : 0 < Nat.choose (2 * n + 1) n := Nat.choose_pos (by omega)
  exact (Nat.le_of_dvd hpos hdvd).trans (choose_two_mul_succ_le_four_pow n)

/-- Chebyshev's upper bound on the primorial: `∏_{p ≤ n} p ≤ 4 ^ n`. -/
private lemma prod_primes_Icc_le_four_pow :
    ∀ n : ℕ, ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ≤ 4 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp
    by_cases hn1 : n = 1
    · subst hn1
      have hempty : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h1, h2⟩, hp⟩
        have : x = 1 := by omega
        exact Nat.not_prime_one (this ▸ hp)
      rw [hempty]; simp
    by_cases heven : n % 2 = 0
    · let m := n / 2
      have hm_eq : n = 2 * m := by omega
      have hsplit : (Finset.Icc 1 n).filter Nat.Prime =
          (Finset.Icc 1 m).filter Nat.Prime ∪ (Finset.Ioc m (2 * m)).filter Nat.Prime := by
        ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        rw [hm_eq]; constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hpm : p ≤ m
          · exact Or.inl ⟨⟨h1, hpm⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨h1, by omega⟩, hp⟩
          · exact ⟨⟨by omega, h2⟩, hp⟩
      have hdisj : Disjoint ((Finset.Icc 1 m).filter Nat.Prime)
          ((Finset.Ioc m (2 * m)).filter Nat.Prime) :=
        Finset.disjoint_left.mpr fun p h1 h2 => by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
          omega
      rw [hsplit, Finset.prod_union hdisj]
      calc (∏ p ∈ (Finset.Icc 1 m).filter Nat.Prime, p) *
            (∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p)
          ≤ 4 ^ m * 4 ^ m := Nat.mul_le_mul (ih m (by omega)) (prod_primes_Ioc_two_mul_le m)
        _ = 4 ^ n := by rw [← pow_add, show m + m = n by omega]
    · let m := n / 2
      have hm_eq : n = 2 * m + 1 := by omega
      have hsplit : (Finset.Icc 1 n).filter Nat.Prime =
          (Finset.Icc 1 (m + 1)).filter Nat.Prime ∪ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime := by
        ext p; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        rw [hm_eq]; constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hpm : p ≤ m + 1
          · exact Or.inl ⟨⟨h1, hpm⟩, hp⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
        · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨h1, by omega⟩, hp⟩
          · exact ⟨⟨by omega, h2⟩, hp⟩
      have hdisj : Disjoint ((Finset.Icc 1 (m + 1)).filter Nat.Prime)
          ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime) :=
        Finset.disjoint_left.mpr fun p h1 h2 => by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
          omega
      rw [hsplit, Finset.prod_union hdisj]
      calc (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) *
            (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p)
          ≤ 4 ^ (m + 1) * 4 ^ m :=
              Nat.mul_le_mul (ih (m + 1) (by omega)) (prod_primes_Ioc_two_mul_succ_le m)
        _ = 4 ^ n := by rw [← pow_add, show m + 1 + m = n by omega]

/-- Chebyshev's `ϑ(n) ≤ n * log 4`. -/
private lemma sum_log_primes_le (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) ≤ (n : ℝ) * Real.log 4 := by
  have hprod_pos : (0 : ℝ) < (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ)) :=
    Finset.prod_pos fun p hp => Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
  have hlog_prod : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) =
      Real.log (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ)) := by
    rw [Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero]
  rw [hlog_prod]
  have hle : (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ)) ≤ (4 : ℝ) ^ n := by
    have h1 := prod_primes_Icc_le_four_pow n
    have h2 : ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p : ℕ) : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) :=
      Nat.cast_le.mpr h1
    simpa [Nat.cast_prod, Nat.cast_pow] using h2
  calc Real.log (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ))
      ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hprod_pos hle
    _ = (n : ℝ) * Real.log 4 := by rw [Real.log_pow]

/-- Elementary factorial log sandwich: `n * log n - n ≤ log (n!) ≤ n * log n`. -/
private lemma log_factorial_bounds (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - (n : ℝ) ≤ Real.log (n.factorial : ℝ) ∧
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · have hexp_ge : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hn_pos) (n + 1)
      have hterm : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
          ∑ k ∈ Finset.range (n + 1), (n : ℝ) ^ k / (k.factorial : ℝ) :=
        Finset.single_le_sum (fun k _ => div_nonneg (pow_nonneg (le_of_lt hn_pos) k)
          (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self n))
      exact hterm.trans hsum
    have hle : (n : ℝ) ^ n / Real.exp (n : ℝ) ≤ (n.factorial : ℝ) := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      rw [div_le_iff₀ hfac_pos] at hexp_ge
      linarith
    have hlog := Real.log_le_log (div_pos (pow_pos hn_pos n) (Real.exp_pos _)) hle
    rw [Real.log_div (pow_ne_zero n (ne_of_gt hn_pos)) (ne_of_gt (Real.exp_pos _)),
      Real.log_pow, Real.log_exp] at hlog
    exact hlog
  · have hnat : n.factorial ≤ n ^ n := by
      have : ∀ k : ℕ, k ≤ n → k.factorial ≤ n ^ k := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Nat.factorial_succ, pow_succ']
          exact Nat.mul_le_mul hk (ih (by omega))
      exact this n (le_refl n)
    have hle : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast hnat
    have hlog := Real.log_le_log hfac_pos hle
    rwa [Real.log_pow] at hlog

/-- Legendre's formula for `n.factorial.factorization p` with explicit summation bound `m`. -/
private lemma legendre_factorization (n p m : ℕ) (hp : Nat.Prime p) (hbound : n < p ^ (m + 1)) :
    n.factorial.factorization p = ∑ k ∈ Finset.Icc 1 m, n / p ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hih := ih (by omega)
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n),
      Finsupp.add_apply, hih]
    have hstep : ∀ k ∈ Finset.Icc 1 m,
        (n + 1) / p ^ k = n / p ^ k + if p ^ k ∣ (n + 1) then 1 else 0 := by
      intro k _
      have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
      rw [Nat.succ_div]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, add_comm]
    congr 1
    -- Show `(n + 1).factorization p = #{k ∈ Icc 1 m | p ^ k ∣ n + 1}`!
    have hcard_eq : (∑ k ∈ Finset.Icc 1 m, if p ^ k ∣ (n + 1) then 1 else 0) =
        ((Finset.Icc 1 m).filter (fun k => p ^ k ∣ (n + 1))).card := by
      simp [Finset.sum_boole]
    rw [hcard_eq]
    have hfac_le_m : (n + 1).factorization p ≤ m := by
      by_contra hgt; push Not at hgt
      have hdvd : p ^ (m + 1) ∣ (n + 1) :=
        (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mpr (by change m + 1 ≤ (n + 1).factorization p; omega)
      have hle := Nat.le_of_dvd (Nat.succ_pos n) hdvd
      omega
    have hfilt : (Finset.Icc 1 m).filter (fun k => p ^ k ∣ (n + 1)) =
        Finset.Icc 1 ((n + 1).factorization p) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      rw [hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)]
      change (1 ≤ k ∧ k ≤ m) ∧ k ≤ (n + 1).factorization p ↔ 1 ≤ k ∧ k ≤ (n + 1).factorization p
      omega
    rw [hfilt, Nat.card_Icc]; change (n + 1).factorization p = (n + 1).factorization p + 1 - 1; omega

/-- Elementary telescoping bound `∑_{k = 1}^{m} 1 / (k * (k + 1)) ≤ 1`. -/
private lemma sum_inv_mul_succ_le_one (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    -- Better: prove exact telescoping formula `∑_{k=1}^m 1/(k(k+1)) = 1 - 1/(m+1)`!
    suffices hexact : ∀ t : ℕ,
        ∑ k ∈ Finset.Icc 1 t, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) = 1 - 1 / ((t : ℝ) + 1) by
      rw [hexact (m + 1)]
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      have : 0 ≤ (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1) := div_nonneg (by norm_num) (le_of_lt hpos)
      linarith
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      have hs : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp), iht]
      push_cast
      have h1 : ((t : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((t : ℝ) + 1 + 1) ≠ 0 := by positivity
      field_simp
      ring

/-- **Mertens' First Theorem (Chebyshev)**: `|∑_{p ≤ n} (log p) / p - log n| ≤ 8` for all `n ≥ 1`. -/
private lemma chebyshev_sum_log_div_prime (n : ℕ) (hn : 1 ≤ n) :
    |∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) - Real.log (n : ℝ)| ≤ 8 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let P := (Finset.Icc 1 n).filter Nat.Prime
  -- Expand `log (n!)` via prime factorization and Legendre's formula!
  have hfac_eq : (n.factorial : ℕ) = ∏ p ∈ P, p ^ (n.factorial.factorization p) := by
    have h1 := (Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)).symm
    rw [Finsupp.prod] at h1
    conv_lhs => rw [h1]
    refine Finset.prod_subset (f := fun p => p ^ (n.factorial.factorization p)) ?_ ?_
    · intro p hp
      rw [Nat.support_factorization] at hp
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le, hpP.dvd_factorial.mp hdvd⟩, hpP⟩
    · intro p _ hpnot
      have h0 : n.factorial.factorization p = 0 := by
        by_contra hne
        exact hpnot (Finsupp.mem_support_iff.mpr hne)
      rw [h0, pow_zero]
  have hlog_fac : Real.log (n.factorial : ℝ) =
      ∑ p ∈ P, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have hcast : (n.factorial : ℝ) = ∏ p ∈ P, ((p : ℝ) ^ (n.factorial.factorization p)) := by
      conv_lhs => rw [hfac_eq]
      push_cast; rfl
    rw [hcast, Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero))]
    refine Finset.sum_congr rfl fun p _ => Real.log_pow _ _
  -- Bound `n.factorial.factorization p` from both sides:
  -- `n / p ≤ v_p(n!) ≤ n / p + n / (p * (p - 1))`!
  have hv_bounds : ∀ p ∈ P,
      ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) ∧
      (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    have hpP : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp2 : 2 ≤ p := hpP.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpP.pos
    have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    have hlt_pow : n < p ^ (n + 1) := by
      calc n < 2 ^ n := Nat.lt_two_pow_self
        _ ≤ p ^ n := Nat.pow_le_pow_left hp2 n
        _ < p ^ (n + 1) := Nat.pow_lt_pow_right hpP.one_lt (Nat.lt_succ_self n)
    have hleg := legendre_factorization n p n hpP hlt_pow
    constructor
    · rw [hleg]
      have h1 : n / p ≤ ∑ k ∈ Finset.Icc 1 n, n / p ^ k := by
        simpa using Finset.single_le_sum (f := fun k => n / p ^ k) (fun _ _ => Nat.zero_le _)
          (Finset.mem_Icc.mpr ⟨le_refl 1, hn⟩)
      exact_mod_cast h1
    · rw [hleg, Nat.cast_sum]
      have hterm : ∀ k ∈ Finset.Icc 1 n, ((n / p ^ k : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) ^ k := by
        intro k _
        rw [le_div_iff₀ (pow_pos hp_pos k)]
        exact_mod_cast Nat.div_mul_le_self n (p ^ k)
      have hsum_le : ∑ k ∈ Finset.Icc 1 n, ((n / p ^ k : ℕ) : ℝ) ≤
          ∑ k ∈ Finset.Icc 1 n, (n : ℝ) / (p : ℝ) ^ k := Finset.sum_le_sum hterm
      -- Split off `k = 1` and bound the geometric tail `∑_{k=2}^n 1/p^k ≤ 1 / (p * (p - 1))`!
      have hgeom : ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (p : ℝ) ^ k ≤
          1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have hsum_r : ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (p : ℝ) ^ k =
            ∑ j ∈ Finset.range n, (1 / (p : ℝ)) * (1 / (p : ℝ)) ^ j := by
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
          · intro a ha b hb h; have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
          · intro j hj; exact ⟨j + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hj; omega), by omega⟩
          · intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [one_div_pow, one_div_mul_one_div, ← pow_succ', Nat.sub_add_cancel hk1]
        rw [hsum_r, ← Finset.mul_sum, geom_sum_eq (by
          have hp_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          intro h
          have h1 : (p : ℝ) = 1 := by field_simp at h; linarith
          linarith)]
        have hpos_den : 0 < 1 - 1 / (p : ℝ) := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
          linarith
        have hnum_le : (1 / (p : ℝ)) ^ n - 1 ≥ -1 := by
          have := pow_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hp_pos)) n
          linarith
        have hfrac_le : ((1 / (p : ℝ)) ^ n - 1) / (1 / (p : ℝ) - 1) ≤ 1 / (1 - 1 / (p : ℝ)) := by
          rw [show ((1 / (p : ℝ)) ^ n - 1) / (1 / (p : ℝ) - 1) =
              (1 - (1 / (p : ℝ)) ^ n) / (1 - 1 / (p : ℝ)) by
                rw [← neg_div_neg_eq]; congr 1 <;> ring]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos_den)
        have hmul := mul_le_mul_of_nonneg_left hfrac_le
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hp_pos))
        have heq_rhs : (1 / (p : ℝ)) * (1 / (1 - 1 / (p : ℝ))) =
            1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
          have hpm1_ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hpm1_pos
          field_simp; ring
        linarith
      calc ∑ k ∈ Finset.Icc 1 n, ((n / p ^ k : ℕ) : ℝ)
          ≤ ∑ k ∈ Finset.Icc 1 n, (n : ℝ) / (p : ℝ) ^ k := hsum_le
        _ = (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (p : ℝ) ^ k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (n : ℝ) * (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left hgeom (le_of_lt hn_pos)
        _ = (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
  -- Bound higher-power sum `∑_{p ∈ P} log p / (p * (p - 1)) ≤ 4`!
  have htail_le : ∑ p ∈ P, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 := by
    have hstep_le : ∀ k ∈ Finset.Icc 2 n,
        Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
        4 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hsqk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hsqkm1_pos : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hkm1_pos
      have hsqk_gt1 : 1 < Real.sqrt (k : ℝ) := by
        rw [Real.lt_sqrt (by norm_num)]
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      have hlog_le : Real.log (k : ℝ) ≤ 2 * (Real.sqrt (k : ℝ) - 1) := by
        have h1 : Real.log (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos hsqk_pos
        have h2 : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
          calc Real.log (k : ℝ) = Real.log (Real.sqrt (k : ℝ) ^ 2) := by
                rw [Real.sq_sqrt (le_of_lt hk_pos)]
            _ = 2 * Real.log (Real.sqrt (k : ℝ)) := by rw [Real.log_pow]; norm_num
        linarith
      have hfac : (k : ℝ) - 1 = (Real.sqrt (k : ℝ) - 1) * (Real.sqrt (k : ℝ) + 1) := by
        have hsq := Real.sq_sqrt (le_of_lt hk_pos)
        nlinarith
      have h1 : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        have hnum : Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤
            (2 * (Real.sqrt (k : ℝ) - 1)) / ((k : ℝ) * ((Real.sqrt (k : ℝ) - 1) * (Real.sqrt (k : ℝ) + 1))) := by
          rw [← hfac]
          exact div_le_div_of_nonneg_right hlog_le (mul_nonneg (le_of_lt hk_pos) (by linarith))
        have hne : Real.sqrt (k : ℝ) - 1 ≠ 0 := by linarith
        have hsimp : (2 * (Real.sqrt (k : ℝ) - 1)) /
            ((k : ℝ) * ((Real.sqrt (k : ℝ) - 1) * (Real.sqrt (k : ℝ) + 1))) =
            2 / ((k : ℝ) * (Real.sqrt (k : ℝ) + 1)) := by
          field_simp
        rw [hsimp] at hnum
        have hden : (k : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) * (Real.sqrt (k : ℝ) + 1) := by nlinarith
        exact hnum.trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos hk_pos hsqk_pos) hden)
      have h2 : 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
          4 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
        have hdiff : Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) =
            1 / (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
          rw [eq_div_iff (by positivity)]
          have hsq1 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (le_of_lt hk_pos)
          have hsq2 : Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) - 1 := by
            rw [Real.sq_sqrt (le_of_lt hkm1_pos), hkm1_eq]
          nlinarith
        have hsq_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
          Real.sqrt_le_sqrt (by rw [hkm1_eq]; linarith)
        have hrew : 1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ) =
            (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) /
              (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by
          field_simp
        rw [hrew, hdiff, div_div]
        have hprod_le : (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) *
            (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) := by
          have hsqk := Real.sq_sqrt (le_of_lt hk_pos)
          nlinarith [mul_le_mul_of_nonneg_right hsq_le (le_of_lt hsqk_pos)]
        have hden_pos : 0 < (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) *
            (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by positivity
        have hinv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) hden_pos hprod_le
        have h42 : (4 : ℝ) / (2 * ((k : ℝ) * Real.sqrt (k : ℝ))) = 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
          field_simp; ring
        have h41 : 4 * (1 / ((Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) *
            (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)))) =
            4 / ((Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) *
            (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ))) := by ring
        linarith
      exact h1.trans h2
    have htele : ∀ t : ℕ, 1 ≤ t →
        ∑ k ∈ Finset.Icc 2 t, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) =
        1 - 1 / Real.sqrt (t : ℝ) := by
      intro t ht
      induction t with
      | zero => omega
      | succ t iht =>
        by_cases ht0 : t = 0
        · subst ht0; simp
        · have hs : Finset.Icc 2 (t + 1) = insert (t + 1) (Finset.Icc 2 t) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hs, Finset.sum_insert (by simp), iht (by omega)]
          have : t + 1 - 1 = t := by omega
          rw [this]; ring
    have hP_sub : P ⊆ Finset.Icc 2 n := fun p hp => by
      obtain ⟨hIcc, hpP⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨hpP.two_le, (Finset.mem_Icc.mp hIcc).2⟩
    have hnn : ∀ k ∈ Finset.Icc 2 n, 0 ≤ Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      exact div_nonneg (Real.log_nonneg h1) (mul_nonneg (by linarith) (by linarith))
    calc ∑ p ∈ P, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
        ≤ ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun k hk _ => hnn k hk
      _ ≤ ∑ k ∈ Finset.Icc 2 n, 4 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) :=
          Finset.sum_le_sum hstep_le
      _ = 4 * (1 - 1 / Real.sqrt (n : ℝ)) := by rw [← Finset.mul_sum, htele n hn]
      _ ≤ 4 := by
          have : 0 ≤ 1 / Real.sqrt (n : ℝ) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
          linarith
  -- Combine upper and lower bounds on `log (n!)`!
  have hlog_fac_bd := log_factorial_bounds n hn
  have hlog4_le : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [he2]
      have := pow_le_pow_left₀ (by norm_num) he1 2
      linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
    rw [← Real.log_exp 2]
    exact Real.log_le_log (by norm_num) h4
  -- Upper bound on `∑_{p ∈ P} log p / p`:
  have hsum_upper : ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (n : ℝ) + 8 := by
    have hfloor_sum : (n : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) -
        ∑ p ∈ P, Real.log (p : ℝ) ≤ Real.log (n.factorial : ℝ) := by
      rw [hlog_fac, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpP : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
      have hdiv_ge : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpP.pos
        have hmod : n < (n / p + 1) * p := by
          have := Nat.div_add_mod n p
          have := Nat.mod_lt n hpP.pos
          nlinarith
        have hmod_r : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hmod
        rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
        exact le_of_lt hmod_r
      have hv_ge : ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) := (hv_bounds p hp).1
      calc (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)
          = ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
        _ ≤ ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hdiv_ge hlogp_nn
        _ ≤ (n.factorial.factorization p : ℝ) * Real.log (p : ℝ) :=
              mul_le_mul_of_nonneg_right hv_ge hlogp_nn
    have hcheb : ∑ p ∈ P, Real.log (p : ℝ) ≤ (n : ℝ) * Real.log 4 := sum_log_primes_le n
    have hmul_le : (n : ℝ) * (∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)) ≤ (n : ℝ) * (Real.log (n : ℝ) + 8) := by
      have : (n : ℝ) * Real.log 4 ≤ 2 * (n : ℝ) := by nlinarith
      linarith [hlog_fac_bd.2]
    exact le_of_mul_le_mul_left hmul_le hn_pos
  -- Lower bound on `∑_{p ∈ P} log p / p`:
  have hsum_lower : Real.log (n : ℝ) - 8 ≤ ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) := by
    have hfac_upper : Real.log (n.factorial : ℝ) ≤
        (n : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) +
        (n : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [hlog_fac, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpP : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
      have hv_le := (hv_bounds p hp).2
      calc (n.factorial.factorization p : ℝ) * Real.log (p : ℝ)
          ≤ ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right hv_le hlogp_nn
        _ = (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
            (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    have hmul_ge : (n : ℝ) * (Real.log (n : ℝ) - 8) ≤
        (n : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) := by
      have h4n : (n : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 * (n : ℝ) := by
        nlinarith
      linarith [hlog_fac_bd.1]
    exact le_of_mul_le_mul_left hmul_ge hn_pos
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Mertens' Second Theorem (difference form)**: there exists an absolute constant `C₁ > 0`
(specifically `C₁ = 24`) such that for all integers `2 ≤ a ≤ b`,
`|∑_{a < p ≤ b} 1/p - log (log b / log a)| ≤ C₁ / log a`. -/
theorem mertens_second_diff :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ a b : ℕ, 2 ≤ a → a ≤ b →
      |∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
        Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))| ≤ C₁ / Real.log (a : ℝ) := by
  refine ⟨28, by norm_num, fun a b ha2 hab => ?_⟩
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  by_cases heq : a = b
  · subst heq
    have hne : Real.log (a : ℝ) ≠ 0 := ne_of_gt hloga_pos
    simp [div_self hne]
    exact div_nonneg (by norm_num) (le_of_lt hloga_pos)
  have hlt : a < b := lt_of_le_of_ne hab heq
  let S (k : ℕ) : ℝ := ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  -- Express `∑_{a < p ≤ b} 1/p` via `S(k) - S(k - 1)`!
  have hdiff_S : ∀ k : ℕ, 2 ≤ k →
      (S k - S (k - 1)) / Real.log (k : ℝ) = if Nat.Prime k then (1 : ℝ) / (k : ℝ) else 0 := by
    intro k hk
    have hlogk_ne : Real.log (k : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k ∉ (Finset.Icc 1 (k - 1)).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    by_cases hkP : Nat.Prime k
    · have hfilt : (Finset.Icc 1 k).filter Nat.Prime =
          insert k ((Finset.Icc 1 (k - 1)).filter Nat.Prime) := by
        rw [hIcc, Finset.filter_insert]; simp [hkP]
      dsimp only [S]
      rw [hfilt, Finset.sum_insert hnot]
      simp only [hkP, ↓reduceIte]
      field_simp; ring
    · have hfilt : (Finset.Icc 1 k).filter Nat.Prime = (Finset.Icc 1 (k - 1)).filter Nat.Prime := by
        rw [hIcc, Finset.filter_insert]; simp [hkP]
      dsimp only [S]
      rw [hfilt]
      simp [hkP]
  have hsum_eq : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Icc (a + 1) b, (S k - S (k - 1)) / Real.log (k : ℝ) := by
    have h1 : Finset.Ioc a b = Finset.Icc (a + 1) b := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    exact (hdiff_S k (by have := (Finset.mem_Icc.mp hk).1; omega)).symm
  -- Abel summation identity on `Icc (a + 1) b`!
  have habel : ∀ m : ℕ, a + 1 ≤ m →
      ∑ k ∈ Finset.Icc (a + 1) m, (S k - S (k - 1)) / Real.log (k : ℝ) =
      S m / Real.log (m : ℝ) - S a / Real.log ((a + 1 : ℕ) : ℝ) +
      ∑ k ∈ Finset.Icc (a + 1) (m - 1), S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm_eq : m = a
      · rw [hm_eq]
        have h1 : Finset.Icc (a + 1) a = ∅ := Finset.Icc_eq_empty (by omega)
        have h2 : Finset.Icc (a + 1) (a + 1) = {a + 1} := Finset.Icc_self (a + 1)
        rw [show a + 1 - 1 = a by omega, h1, h2]
        simp only [Finset.sum_singleton, Finset.sum_empty, add_zero, show a + 1 - 1 = a by omega]
        ring
      · have hle : a + 1 ≤ m := by omega
        have hIcc1 : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc (a + 1) m = insert m (Finset.Icc (a + 1) (m - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc1, Finset.sum_insert (by simp), ih hle, show m + 1 - 1 = m by omega,
          hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        ring
  rw [hsum_eq, habel b (by omega)]
  -- Split `S k = Real.log k + E k` where `|E k| ≤ 8`!
  let E (k : ℕ) : ℝ := S k - Real.log (k : ℝ)
  have hE_bd : ∀ k : ℕ, 1 ≤ k → |E k| ≤ 8 := fun k hk => chebyshev_sum_log_div_prime k hk
  have hSk : ∀ k : ℕ, S k = Real.log (k : ℝ) + E k := fun k => by dsimp [E]; ring
  -- Bound the main sum `∑_{k = a + 1}^{b - 1} log k * (1 / log k - 1 / log (k + 1))` against `log(log b / log(a + 1))`!
  have hmain_step : ∀ k ∈ Finset.Icc (a + 1) (b - 1),
      Real.log (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ)) -
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ∧
      Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
    have hlk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : k ≤ k + 1))
    have hdiff_le1 : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 := by
      rw [← Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr (by omega : 0 < k + 1))
        (Nat.cast_pos.mpr (by omega : 0 < k)))
      have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
        push_cast; field_simp; ring
      have h3 : (1 : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k)) (by positivity)
      linarith
    have hrew : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) := by
      field_simp
    constructor
    · -- Lower bound: `log(L₁/L) ≤ (L₁ - L) / L = (L₁ - L) / L₁ + (L₁ - L) * (1/L - 1/L₁) ≤ (L₁ - L)/L₁ + (1/L - 1/L₁)`!
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlk1_pos hlk_pos)
      have h2 : Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ) - 1 =
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) := by field_simp
      have h3 : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) -
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) =
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) *
            (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by ring
      have h4 : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hlk_pos hlk_le)
      have h5 : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by nlinarith
      rw [hrew]; linarith
    · -- Upper bound: `(L₁ - L) / L₁ = 1 - L/L₁ ≤ -log(L/L₁) = log(L₁/L)`!
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlk_pos hlk1_pos)
      have h2 : Real.log (Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ)) =
          -Real.log (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ)) := by
        rw [Real.log_div (ne_of_gt hlk_pos) (ne_of_gt hlk1_pos),
          Real.log_div (ne_of_gt hlk1_pos) (ne_of_gt hlk_pos)]
        ring
      have h3 : 1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) =
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log ((k + 1 : ℕ) : ℝ) := by field_simp
      rw [hrew]; linarith
  -- Telescope both `log(log(k+1)/log k)` and `1/log k - 1/log(k+1)` over `Icc (a + 1) (b - 1)`!
  have htele_inv : ∀ m : ℕ, a + 1 ≤ m →
      ∑ k ∈ Finset.Icc (a + 1) (m - 1), (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
      1 / Real.log ((a + 1 : ℕ) : ℝ) - 1 / Real.log (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hma : m = a
      · rw [hma, show a + 1 - 1 = a by omega, Finset.Icc_eq_empty (by omega)]
        simp
      · have hle : a + 1 ≤ m := by omega
        have hIcc : Finset.Icc (a + 1) m = insert m (Finset.Icc (a + 1) (m - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [show m + 1 - 1 = m by omega, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          ih hle]
        ring
  have htele_ll : ∀ m : ℕ, a + 1 ≤ m →
      ∑ k ∈ Finset.Icc (a + 1) (m - 1), Real.log (Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ)) =
      Real.log (Real.log (m : ℝ) / Real.log ((a + 1 : ℕ) : ℝ)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hma : m = a
      · rw [hma, show a + 1 - 1 = a by omega, Finset.Icc_eq_empty (by omega)]
        simp
      · have hle : a + 1 ≤ m := by omega
        have hIcc : Finset.Icc (a + 1) m = insert m (Finset.Icc (a + 1) (m - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [show m + 1 - 1 = m by omega, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          ih hle]
        have hlm_ne : Real.log (m : ℝ) ≠ 0 :=
          ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < m)))
        have hlm1_ne : Real.log ((m + 1 : ℕ) : ℝ) ≠ 0 :=
          ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1)))
        have hla1_ne : Real.log ((a + 1 : ℕ) : ℝ) ≠ 0 :=
          ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < a + 1)))
        rw [Real.log_div hlm1_ne hlm_ne, Real.log_div hlm_ne hla1_ne, Real.log_div hlm1_ne hla1_ne]
        ring
  have hlog_a1_pos : 0 < Real.log ((a + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < a + 1))
  have hlog_b_pos : 0 < Real.log (b : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hloga_le_a1 : Real.log (a : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : a ≤ a + 1))
  have hloga1_le_b : Real.log ((a + 1 : ℕ) : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : a + 1 ≤ b))
  have hinv_a1_le : 1 / Real.log ((a + 1 : ℕ) : ℝ) ≤ 1 / Real.log (a : ℝ) :=
    one_div_le_one_div_of_le hloga_pos hloga_le_a1
  have hinv_b_le : 1 / Real.log (b : ℝ) ≤ 1 / Real.log (a : ℝ) :=
    one_div_le_one_div_of_le hloga_pos (hloga_le_a1.trans hloga1_le_b)
  -- Bound the error sum `|∑ E k * (1/log k - 1/log(k+1))| ≤ 8 / log a`!
  have hE_sum_bd : |∑ k ∈ Finset.Icc (a + 1) (b - 1),
      E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| ≤ 8 / Real.log (a : ℝ) := by
    calc |∑ k ∈ Finset.Icc (a + 1) (b - 1),
            E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))|
        ≤ ∑ k ∈ Finset.Icc (a + 1) (b - 1),
            |E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc (a + 1) (b - 1),
            8 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
          have hlk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
          have hlk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : k ≤ k + 1))
          have hnn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hlk_pos hlk_le)
          rw [abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_right (hE_bd k (by omega)) hnn
      _ = 8 * (1 / Real.log ((a + 1 : ℕ) : ℝ) - 1 / Real.log (b : ℝ)) := by
          rw [← Finset.mul_sum, htele_inv b (by omega)]
      _ ≤ 8 / Real.log (a : ℝ) := by
          have : 0 ≤ 1 / Real.log (b : ℝ) := div_nonneg (by norm_num) (le_of_lt hlog_b_pos)
          have : 8 * (1 / Real.log ((a + 1 : ℕ) : ℝ) - 1 / Real.log (b : ℝ)) ≤ 8 * (1 / Real.log (a : ℝ)) := by linarith
          linarith [show 8 * (1 / Real.log (a : ℝ)) = 8 / Real.log (a : ℝ) by ring]
  -- Bound the main sum difference against `log(log b / log(a + 1))`!
  have hmain_sum_bd :
      Real.log (Real.log (b : ℝ) / Real.log ((a + 1 : ℕ) : ℝ)) - 1 / Real.log (a : ℝ) ≤
      ∑ k ∈ Finset.Icc (a + 1) (b - 1),
        Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ∧
      ∑ k ∈ Finset.Icc (a + 1) (b - 1),
        Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log (b : ℝ) / Real.log ((a + 1 : ℕ) : ℝ)) := by
    constructor
    · have h1 := Finset.sum_le_sum fun k hk => (hmain_step k hk).1
      rw [Finset.sum_sub_distrib, htele_ll b (by omega), htele_inv b (by omega)] at h1
      have : 0 ≤ 1 / Real.log (b : ℝ) := div_nonneg (by norm_num) (le_of_lt hlog_b_pos)
      linarith
    · have h2 := Finset.sum_le_sum fun k hk => (hmain_step k hk).2
      rwa [htele_ll b (by omega)] at h2
  -- Bound the step from `log(a + 1)` to `log a`: `0 ≤ log(log(a+1)/log a) ≤ 1 / log a` and `0 ≤ 1 - log a / log(a+1) ≤ 1 / log a`!
  have hstep_a : Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ) ≤ 1 := by
    rw [← Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
    have h1 := Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr (by omega : 0 < a + 1))
      (Nat.cast_pos.mpr (by omega : 0 < a)))
    have h2 : ((a + 1 : ℕ) : ℝ) / (a : ℝ) - 1 = 1 / (a : ℝ) := by push_cast; field_simp; ring
    have h3 : (1 : ℝ) / (a : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ a)) (by positivity)
    linarith
  have hll_step_nn : 0 ≤ Real.log (Real.log ((a + 1 : ℕ) : ℝ) / Real.log (a : ℝ)) :=
    Real.log_nonneg ((one_le_div hloga_pos).mpr hloga_le_a1)
  have hll_step_le : Real.log (Real.log ((a + 1 : ℕ) : ℝ) / Real.log (a : ℝ)) ≤ 1 / Real.log (a : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlog_a1_pos hloga_pos)
    have h2 : Real.log ((a + 1 : ℕ) : ℝ) / Real.log (a : ℝ) - 1 =
        (Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ)) / Real.log (a : ℝ) := by field_simp
    have h3 := div_le_div_of_nonneg_right hstep_a (le_of_lt hloga_pos)
    linarith
  have hll_split : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) =
      Real.log (Real.log (b : ℝ) / Real.log ((a + 1 : ℕ) : ℝ)) +
      Real.log (Real.log ((a + 1 : ℕ) : ℝ) / Real.log (a : ℝ)) := by
    rw [Real.log_div (ne_of_gt hlog_b_pos) (ne_of_gt hloga_pos),
      Real.log_div (ne_of_gt hlog_b_pos) (ne_of_gt hlog_a1_pos),
      Real.log_div (ne_of_gt hlog_a1_pos) (ne_of_gt hloga_pos)]
    ring
  -- Combine boundary terms + main sum + error sum!
  have hsum_split :
      ∑ k ∈ Finset.Icc (a + 1) (b - 1), S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
      ∑ k ∈ Finset.Icc (a + 1) (b - 1), Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
      ∑ k ∈ Finset.Icc (a + 1) (b - 1), E k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [hSk k]; ring
  have hSb : S b / Real.log (b : ℝ) = 1 + E b / Real.log (b : ℝ) := by
    rw [hSk b, add_div, div_self (ne_of_gt hlog_b_pos)]
  have hSa : S a / Real.log ((a + 1 : ℕ) : ℝ) =
      Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ) + E a / Real.log ((a + 1 : ℕ) : ℝ) := by
    rw [hSk a, add_div]
  have hbound_ratio : 0 ≤ 1 - Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ) ∧
      1 - Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ) ≤ 1 / Real.log (a : ℝ) := by
    have hrew : 1 - Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ) =
        (Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ)) / Real.log ((a + 1 : ℕ) : ℝ) := by field_simp
    rw [hrew]
    constructor
    · exact div_nonneg (by linarith) (le_of_lt hlog_a1_pos)
    · calc (Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ)) / Real.log ((a + 1 : ℕ) : ℝ)
          ≤ 1 / Real.log ((a + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hstep_a (le_of_lt hlog_a1_pos)
        _ ≤ 1 / Real.log (a : ℝ) := hinv_a1_le
  have hEb : |E b / Real.log (b : ℝ)| ≤ 8 / Real.log (a : ℝ) := by
    rw [abs_div, abs_of_pos hlog_b_pos]
    calc |E b| / Real.log (b : ℝ)
        ≤ 8 / Real.log (b : ℝ) := div_le_div_of_nonneg_right (hE_bd b (by omega)) (le_of_lt hlog_b_pos)
      _ = 8 * (1 / Real.log (b : ℝ)) := by ring
      _ ≤ 8 * (1 / Real.log (a : ℝ)) := mul_le_mul_of_nonneg_left hinv_b_le (by norm_num)
      _ = 8 / Real.log (a : ℝ) := by ring
  have hEa : |E a / Real.log ((a + 1 : ℕ) : ℝ)| ≤ 8 / Real.log (a : ℝ) := by
    rw [abs_div, abs_of_pos hlog_a1_pos]
    calc |E a| / Real.log ((a + 1 : ℕ) : ℝ)
        ≤ 8 / Real.log ((a + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (hE_bd a (by omega)) (le_of_lt hlog_a1_pos)
      _ = 8 * (1 / Real.log ((a + 1 : ℕ) : ℝ)) := by ring
      _ ≤ 8 * (1 / Real.log (a : ℝ)) := mul_le_mul_of_nonneg_left hinv_a1_le (by norm_num)
      _ = 8 / Real.log (a : ℝ) := by ring
  rw [hsum_split, hSb, hSa, hll_split]
  rw [abs_le] at hE_sum_bd hEb hEa ⊢
  have h8 : 8 / Real.log (a : ℝ) = 8 * (1 / Real.log (a : ℝ)) := by ring
  have h28 : 28 / Real.log (a : ℝ) = 28 * (1 / Real.log (a : ℝ)) := by ring
  have hpos_inv : 0 < 1 / Real.log (a : ℝ) := div_pos (by norm_num) hloga_pos
  constructor <;> linarith [hmain_sum_bd.1, hmain_sum_bd.2, hbound_ratio.1, hbound_ratio.2,
    hll_step_nn, hll_step_le]

private lemma real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have h0a := h0 a (Finset.mem_insert_self a s)
    have hlea := hle a (Finset.mem_insert_self a s)
    have hih := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    have h0s : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hlea hih h0s (h0a.trans hlea)

/-- Elementary Mertens Euler product lower bound: `∃ c > 0, ∀ T ≥ 2, c / log T ≤ ∏_{p ≤ T} (1 - 1/p)`. -/
private lemma prod_one_sub_inv_prime_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ T : ℕ, 2 ≤ T →
      c / Real.log (T : ℝ) ≤ ∏ p ∈ (Finset.Icc 1 T).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) := by
  obtain ⟨C₁, hC₁, hmert⟩ := mertens_second_diff
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  let c : ℝ := (1 / 2 : ℝ) * Real.log 2 * Real.exp (-(C₁ / Real.log 2 + 1))
  refine ⟨c, by positivity, fun T hT => ?_⟩
  -- For `0 ≤ t ≤ 1/3`, `exp(-t - t^2) ≤ 1 - t` (since `(1 - t) * exp(t + t^2) ≥ (1 - t)(1 + t + t^2 + t^2/2) = 1 + t^2/2 - 3 t^3/2 ≥ 1`)!
  have hexp_sub : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 3 → Real.exp (-t - t ^ 2) ≤ 1 - t := by
    intro t ht0 ht3
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ t + t ^ 2) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    have hpoly : 1 ≤ (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) := by nlinarith
    have hmul : (1 - t) * (1 + (t + t ^ 2) + (t + t ^ 2) ^ 2 / 2) ≤ (1 - t) * Real.exp (t + t ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h1 : 1 ≤ (1 - t) * Real.exp (t + t ^ 2) := hpoly.trans hmul
    rw [show -t - t ^ 2 = -(t + t ^ 2) by ring, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have h2_mem : 2 ∈ (Finset.Icc 1 T).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hT⟩, Nat.prime_two⟩
  have hsplit : (Finset.Icc 1 T).filter Nat.Prime =
      insert 2 ((Finset.Ioc 2 T).filter Nat.Prime) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · exact Or.inr ⟨⟨by have := hp.two_le; omega, h2⟩, hp⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨by omega, hT⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have h2_not : 2 ∉ (Finset.Ioc 2 T).filter Nat.Prime := by simp
  rw [hsplit, Finset.prod_insert h2_not]
  have hodd_prod : Real.exp (-(∑ p ∈ (Finset.Ioc 2 T).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      ∑ p ∈ (Finset.Ioc 2 T).filter Nat.Prime, ((1 : ℝ) / (p : ℝ)) ^ 2) ≤
      ∏ p ∈ (Finset.Ioc 2 T).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) := by
    rw [show -(∑ p ∈ (Finset.Ioc 2 T).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        ∑ p ∈ (Finset.Ioc 2 T).filter Nat.Prime, ((1 : ℝ) / (p : ℝ)) ^ 2 =
        ∑ p ∈ (Finset.Ioc 2 T).filter Nat.Prime, (-(1 / (p : ℝ)) - (1 / (p : ℝ)) ^ 2) by
          rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]]
    rw [Real.exp_sum]
    refine real_prod_le_prod _ _ _ (fun p _ => le_of_lt (Real.exp_pos _)) fun p hp => ?_
    have hp3 : 3 ≤ p := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1; omega
    have hinv_le : (1 : ℝ) / (p : ℝ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp3)
    exact hexp_sub (1 / (p : ℝ)) (by positivity) hinv_le
  -- Bound `∑_{2 < p ≤ T} 1/p^2 ≤ 1` via `1/p^2 ≤ 1/((p-1)*p)` and `sum_inv_mul_succ_le_one`!
  have hsq_sum : ∑ p ∈ (Finset.Ioc 2 T).filter Nat.Prime, ((1 : ℝ) / (p : ℝ)) ^ 2 ≤ 1 := by
    have hsub : (Finset.Ioc 2 T).filter Nat.Prime ⊆ Finset.Icc 2 T := fun p hp => by
      have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    have h1 : ∑ p ∈ (Finset.Ioc 2 T).filter Nat.Prime, ((1 : ℝ) / (p : ℝ)) ^ 2 ≤
        ∑ k ∈ Finset.Icc 2 T, ((1 : ℝ) / (k : ℝ)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    have h2 : ∑ k ∈ Finset.Icc 2 T, ((1 : ℝ) / (k : ℝ)) ^ 2 ≤
        ∑ j ∈ Finset.Icc 1 (T - 1), (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) := by
      have hbij : ∑ k ∈ Finset.Icc 2 T, ((1 : ℝ) / (k : ℝ)) ^ 2 =
          ∑ j ∈ Finset.Icc 1 (T - 1), ((1 : ℝ) / ((j : ℝ) + 1)) ^ 2 := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; exact Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega)
        · intro a ha b hb h; have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
        · intro j hj; exact ⟨j + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega), by omega⟩
        · intro k hk
          have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
          rw [Nat.cast_sub hk1, Nat.cast_one]; ring_nf
      rw [hbij]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact (h1.trans h2).trans (sum_inv_mul_succ_le_one (T - 1))
  have hm := hmert 2 T (le_refl 2) hT
  have hsum_p_le : ∑ p ∈ (Finset.Ioc 2 T).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (T : ℝ) / Real.log 2) + C₁ / Real.log 2 := by
    have := (abs_le.mp hm).2; linarith
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hexp_ge : (Real.log 2 / Real.log (T : ℝ)) * Real.exp (-(C₁ / Real.log 2 + 1)) ≤
      Real.exp (-(∑ p ∈ (Finset.Ioc 2 T).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        ∑ p ∈ (Finset.Ioc 2 T).filter Nat.Prime, ((1 : ℝ) / (p : ℝ)) ^ 2) := by
    have h1 : Real.log 2 / Real.log (T : ℝ) = Real.exp (-Real.log (Real.log (T : ℝ) / Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_log (div_pos hlogT_pos hlog2_pos), inv_div]
    rw [h1, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hhalf : (1 - (1 : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  rw [hhalf]
  have hgoal : c / Real.log (T : ℝ) =
      (1 / 2 : ℝ) * ((Real.log 2 / Real.log (T : ℝ)) * Real.exp (-(C₁ / Real.log 2 + 1))) := by
    dsimp [c]; ring
  rw [hgoal]
  exact mul_le_mul_of_nonneg_left (hexp_ge.trans hodd_prod) (by norm_num)

/-- Elementary Euler-product bound for `S`-smooth integers: for any finite set `S` of primes and
any bound `N`, `∑_{1 ≤ k ≤ N, k.primeFactors ⊆ S} 1/k ≤ ∏_{p ∈ S} (1 - 1/p)⁻¹`. -/
private lemma smooth_recipSum_le (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (N : ℕ) :
    ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k.primeFactors ⊆ S), (1 : ℝ) / (k : ℝ) ≤
      ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 N).filter (fun k => k.primeFactors ⊆ ∅) ⊆ {1} := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_singleton]
      by_contra hne1
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne1
      have hmem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
      exact Finset.notMem_empty p (hk.2 hmem)
    calc ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k.primeFactors ⊆ ∅), (1 : ℝ) / (k : ℝ)
        ≤ ∑ k ∈ ({1} : Finset ℕ), (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | insert p S hp_not ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hIH := ih hS'
    rw [Finset.prod_insert hp_not]
    let F := (Finset.Icc 1 N).filter (fun k => k.primeFactors ⊆ insert p S)
    let G := (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ S)
    have hmaps : ∀ k ∈ F, k.factorization p ∈ Finset.range (N + 1) := by
      intro k hk
      rw [Finset.mem_range]
      have hk1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have hkN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
      have hpow : p ^ (k.factorization p) ≤ k :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p)
      have h2 : k.factorization p < 2 ^ (k.factorization p) := Nat.lt_two_pow_self
      have h3 : 2 ^ (k.factorization p) ≤ p ^ (k.factorization p) :=
        Nat.pow_le_pow_left hp.two_le _
      omega
    have hdecomp := (Finset.sum_fiberwise_of_maps_to (s := F) (t := Finset.range (N + 1))
      (g := fun k => k.factorization p) (f := fun k => (1 : ℝ) / (k : ℝ)) hmaps).symm
    have hfiber : ∀ e ∈ Finset.range (N + 1),
        ∑ k ∈ F.filter (fun k => k.factorization p = e), (1 : ℝ) / (k : ℝ) ≤
          ((1 : ℝ) / (p : ℝ)) ^ e * ∑ m ∈ G, (1 : ℝ) / (m : ℝ) := by
      intro e _
      let Fe := F.filter (fun k => k.factorization p = e)
      have hdiv_mem : ∀ k ∈ Fe, k / p ^ e ∈ G := by
        intro k hk
        rw [Finset.mem_filter] at hk
        have hkF := Finset.mem_filter.mp hk.1
        have hkIcc := Finset.mem_Icc.mp hkF.1
        have he : k.factorization p = e := hk.2
        have hdvd : p ^ e ∣ k := he ▸ Nat.ordProj_dvd k p
        have hpos_pe : 0 < p ^ e := pow_pos hp.pos e
        have hm_pos : 1 ≤ k / p ^ e := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hpos_pe
        have hm_le : k / p ^ e ≤ N := (Nat.div_le_self k (p ^ e)).trans hkIcc.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, ?_⟩
        intro q hq
        rw [Nat.mem_primeFactors] at hq
        have hq_dvd_k : q ∣ k := hq.2.1.trans (Nat.div_dvd_of_dvd hdvd)
        have hq_in : q ∈ insert p S := hkF.2 (Nat.mem_primeFactors.mpr ⟨hq.1, hq_dvd_k, by omega⟩)
        rcases Finset.mem_insert.mp hq_in with hqp | hqS
        · exfalso
          rw [hqp] at hq
          have hpe1 : p ^ (e + 1) ∣ k := by
            obtain ⟨t, ht⟩ := hq.2.1
            have hmul := Nat.div_mul_cancel hdvd
            refine ⟨t, ?_⟩
            calc k = (k / p ^ e) * p ^ e := hmul.symm
              _ = (p * t) * p ^ e := by rw [ht]
              _ = p ^ (e + 1) * t := by rw [pow_succ]; ring
          have hle_fac : e + 1 ≤ k.factorization p :=
            (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
          omega
        · exact hqS
      have hterm : ∀ k ∈ Fe,
          (1 : ℝ) / (k : ℝ) = ((1 : ℝ) / (p : ℝ)) ^ e * ((1 : ℝ) / ((k / p ^ e : ℕ) : ℝ)) := by
        intro k hk
        rw [Finset.mem_filter] at hk
        have hdvd : p ^ e ∣ k := hk.2 ▸ Nat.ordProj_dvd k p
        have hmul : (k / p ^ e) * p ^ e = k := Nat.div_mul_cancel hdvd
        have hcast : (k : ℝ) = ((k / p ^ e : ℕ) : ℝ) * (p : ℝ) ^ e := by exact_mod_cast hmul.symm
        rw [hcast, one_div_pow, one_div, one_div, one_div, mul_inv, mul_comm]
      have hinj : Set.InjOn (fun k => k / p ^ e) (Fe : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        have hda : p ^ e ∣ a := ha.2 ▸ Nat.ordProj_dvd a p
        have hdb : p ^ e ∣ b := hb.2 ▸ Nat.ordProj_dvd b p
        calc a = (a / p ^ e) * p ^ e := (Nat.div_mul_cancel hda).symm
          _ = (b / p ^ e) * p ^ e := by rw [hab]
          _ = b := Nat.div_mul_cancel hdb
      calc ∑ k ∈ Fe, (1 : ℝ) / (k : ℝ)
          = ∑ k ∈ Fe, ((1 : ℝ) / (p : ℝ)) ^ e * ((1 : ℝ) / ((k / p ^ e : ℕ) : ℝ)) :=
            Finset.sum_congr rfl hterm
        _ = ((1 : ℝ) / (p : ℝ)) ^ e * ∑ k ∈ Fe, (1 : ℝ) / ((k / p ^ e : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
        _ = ((1 : ℝ) / (p : ℝ)) ^ e * ∑ m ∈ Fe.image (fun k => k / p ^ e), (1 : ℝ) / (m : ℝ) := by
            rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
        _ ≤ ((1 : ℝ) / (p : ℝ)) ^ e * ∑ m ∈ G, (1 : ℝ) / (m : ℝ) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
              (pow_nonneg (by positivity) _)
            intro m hm
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
            exact hdiv_mem k hk
    have hgeom : ∑ e ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤
        (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hlt1 : (1 : ℝ) / (p : ℝ) < 1 := by
        have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
      rw [geom_sum_eq (ne_of_lt hlt1),
        show ((1 / (p : ℝ)) ^ (N + 1) - 1) / (1 / (p : ℝ) - 1) =
          (1 - (1 / (p : ℝ)) ^ (N + 1)) / (1 - 1 / (p : ℝ)) by
            rw [← neg_div_neg_eq]; congr 1 <;> ring,
        ← one_div]
      exact div_le_div_of_nonneg_right
        (by have := pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ)) (N + 1); linarith)
        (by linarith)
    have hprod_nn : 0 ≤ ∏ q ∈ S, (1 - (1 : ℝ) / (q : ℝ))⁻¹ := by
      refine Finset.prod_nonneg fun q hq => inv_nonneg.mpr ?_
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hS' q hq).two_le
      have : (1 : ℝ) / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
      linarith
    calc ∑ k ∈ F, (1 : ℝ) / (k : ℝ)
        = ∑ e ∈ Finset.range (N + 1),
            ∑ k ∈ F.filter (fun k => k.factorization p = e), (1 : ℝ) / (k : ℝ) := hdecomp
      _ ≤ ∑ e ∈ Finset.range (N + 1),
            ((1 : ℝ) / (p : ℝ)) ^ e * ∑ m ∈ G, (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum hfiber
      _ = (∑ e ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ e) *
            ∑ m ∈ G, (1 : ℝ) / (m : ℝ) := by rw [← Finset.sum_mul]
      _ ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ * ∏ q ∈ S, (1 - (1 : ℝ) / (q : ℝ))⁻¹ :=
          mul_le_mul hgeom hIH (Finset.sum_nonneg fun _ _ => by positivity)
            (inv_nonneg.mpr (by
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
              have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
              linarith))

/-- Elementary Euler product upper bound: `∏_{p ≤ T} (1 - 1/p) ≤ 1 / log T` (for `T ≥ 2`). -/
private lemma prod_one_sub_inv_prime_le (T : ℕ) (hT : 2 ≤ T) :
    ∏ p ∈ (Finset.Icc 1 T).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 / Real.log (T : ℝ) := by
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hH_ge : Real.log (T : ℝ) ≤ ∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / (k : ℝ) := by
    have htele : ∀ m : ℕ, 1 ≤ m →
        Real.log ((m + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ihr =>
        by_cases hr0 : r = 0
        · subst hr0
          simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          norm_num at this ⊢; linarith
        · have hr1 : 1 ≤ r := by omega
          have hI : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp)]
          have h1 := Real.log_le_sub_one_of_pos
            (div_pos (Nat.cast_pos.mpr (by omega : 0 < r + 2))
              (Nat.cast_pos.mpr (by omega : 0 < r + 1)))
          rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega))
            (Nat.cast_ne_zero.mpr (by omega))] at h1
          have h2 : ((r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) - 1 = 1 / ((r + 1 : ℕ) : ℝ) := by
            push_cast; field_simp; ring
          linarith [ihr hr1]
    have hle := htele T (by omega)
    have hlog_le : Real.log (T : ℝ) ≤ Real.log ((T + 1 : ℕ) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : T ≤ T + 1))
    linarith
  let P := (Finset.Icc 1 T).filter Nat.Prime
  have hprod_pos : 0 < ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hfilter_eq : (Finset.Icc 1 T).filter (fun k => k.primeFactors ⊆ P) = Finset.Icc 1 T := by
    rw [Finset.filter_eq_self]
    intro k hk p hp
    rw [Nat.mem_primeFactors] at hp
    have hkT : k ≤ T := (Finset.mem_Icc.mp hk).2
    have hle : p ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hp.2.2) hp.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1.one_le, hle.trans hkT⟩, hp.1⟩
  have heuler : ∑ k ∈ Finset.Icc 1 T, (1 : ℝ) / (k : ℝ) ≤
      ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    have h := smooth_recipSum_le P (fun p hp => (Finset.mem_filter.mp hp).2) T
    rwa [hfilter_eq] at h
  have hcomb : Real.log (T : ℝ) ≤ (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact hH_ge.trans heuler
  rw [le_inv_comm₀ hlogT_pos hprod_pos] at hcomb
  rwa [← one_div] at hcomb

/-! ### Part 2: Schinzel–Szekeres Sets `A(y)`, `B(y)` and Density Zero of `A(y)` -/

/-- The Schinzel–Szekeres function `F(n) = max { d * minFac d : d ∣ n, d ≥ 2 }` (with `F(1) = 1`). -/
def ssFun (n : ℕ) : ℕ :=
  if n ≤ 1 then n
  else ((n.divisors.filter (fun d => 2 ≤ d)).image (fun d => d * d.minFac)).sup id

private lemma ssFun_one : ssFun 1 = 1 := by simp [ssFun]

private lemma ssFun_ge_of_dvd {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hd2 : 2 ≤ d) :
    d * d.minFac ≤ ssFun n := by
  have hn2 : ¬ n ≤ 1 := by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd; omega
  simp only [ssFun, hn2, ↓reduceIte]
  have hmem : d * d.minFac ∈ (n.divisors.filter (fun d => 2 ≤ d)).image (fun d => d * d.minFac) :=
    Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn⟩, hd2⟩, rfl⟩
  exact Finset.le_sup (f := id) hmem

private lemma ssFun_le_iff {n y : ℕ} (hn : 1 ≤ n) (hy : 1 ≤ y) :
    ssFun n ≤ y ↔ ∀ d, d ∣ n → 2 ≤ d → d * d.minFac ≤ y := by
  constructor
  · intro h d hd hd2
    exact (ssFun_ge_of_dvd (by omega) hd hd2).trans h
  · intro h
    by_cases hn1 : n ≤ 1
    · have : n = 1 := by omega
      subst this; simpa [ssFun] using hy
    · simp only [ssFun, hn1, ↓reduceIte]
      rw [Finset.sup_le_iff]
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      exact h d hd.1.1 hd.2

private lemma ssFun_mono_dvd {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (hdvd : d ∣ n) :
    ssFun d ≤ ssFun n := by
  have hfn : 1 ≤ ssFun n := by
    by_cases hn1 : n ≤ 1
    · have : n = 1 := by omega
      subst this; simp [ssFun]
    · have hge := ssFun_ge_of_dvd (by omega) (dvd_refl n) (by omega)
      have hmf := Nat.minFac_pos n
      nlinarith
  rw [ssFun_le_iff hd hfn]
  intro k hk hk2
  exact ssFun_ge_of_dvd (by omega) (hk.trans hdvd) hk2

private lemma le_ssFun {n : ℕ} (hn : 1 ≤ n) : n ≤ ssFun n := by
  by_cases hn1 : n ≤ 1
  · have : n = 1 := by omega
    subst this; simp [ssFun]
  · have hge := ssFun_ge_of_dvd (by omega) (dvd_refl n) (by omega)
    have hmf : 1 ≤ n.minFac := Nat.minFac_pos n
    nlinarith

/-- `A(y) = { n ∈ {1, …, y} : F(n) ≤ y }`. -/
def ssA (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter (fun n => ssFun n ≤ y)

/-- `B(y) = { n ∈ {2, …, y} : F(n) > y and ∀ d ∣ n, d < n → F(d) ≤ y }`. -/
def ssB (y : ℕ) : Finset ℕ :=
  (Finset.Icc 2 y).filter (fun n => y < ssFun n ∧ ∀ d ∈ n.divisors, d < n → ssFun d ≤ y)

private lemma ssB_self_mul_minFac_gt {y n : ℕ} (hy : 1 ≤ y) (hn : n ∈ ssB y) :
    y < n * n.minFac := by
  rw [ssB, Finset.mem_filter, Finset.mem_Icc] at hn
  by_contra hle
  push Not at hle
  have hfn : ssFun n ≤ y := by
    rw [ssFun_le_iff (by omega) hy]
    intro d hd hd2
    by_cases hdn : d = n
    · subst hdn; exact hle
    · have hlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hdn
      have hfd := hn.2.2 d (Nat.mem_divisors.mpr ⟨hd, by omega⟩) hlt
      exact (ssFun_ge_of_dvd (by omega) (dvd_refl d) hd2).trans hfd
  omega

/-- Key Schinzel–Szekeres LCM property: distinct `m, n ∈ B(y)` satisfy `lcm(m, n) > y`. -/
private lemma ssB_lcm_gt {y m n : ℕ} (hy : 1 ≤ y) (hm : m ∈ ssB y) (hn : n ∈ ssB y) (hne : m ≠ n) :
    y < Nat.lcm m n := by
  have hm_mem := hm; have hn_mem := hn
  rw [ssB, Finset.mem_filter, Finset.mem_Icc] at hm_mem hn_mem
  have hm_not_dvd : ¬ m ∣ n := by
    intro hdvd
    have hlt : m < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
    have := hn_mem.2.2 m (Nat.mem_divisors.mpr ⟨hdvd, by omega⟩) hlt
    omega
  have hn_not_dvd : ¬ n ∣ m := by
    intro hdvd
    have hlt : n < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne.symm
    have := hm_mem.2.2 n (Nat.mem_divisors.mpr ⟨hdvd, by omega⟩) hlt
    omega
  let L := Nat.lcm m n
  have hL_pos : 0 < L := Nat.lcm_pos (by omega) (by omega)
  have hmL : m ∣ L := Nat.dvd_lcm_left m n
  have hnL : n ∣ L := Nat.dvd_lcm_right m n
  let a := L / n
  let b := L / m
  have ha_mul : n * a = L := Nat.mul_div_cancel' hnL
  have hb_mul : m * b = L := Nat.mul_div_cancel' hmL
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha1 : a = 1 := by
      have : 0 < a := Nat.div_pos (Nat.le_of_dvd hL_pos hnL) (by omega)
      omega
    have hLn : L = n := by rw [← ha_mul, ha1, mul_one]
    exact hm_not_dvd (hLn ▸ hmL)
  have hb2 : 2 ≤ b := by
    by_contra hlt
    have hb1 : b = 1 := by
      have : 0 < b := Nat.div_pos (Nat.le_of_dvd hL_pos hmL) (by omega)
      omega
    have hLm : L = m := by rw [← hb_mul, hb1, mul_one]
    exact hn_not_dvd (hLm ▸ hnL)
  have ha_dvd_m : a ∣ m := by
    have hgm : Nat.gcd m n * L = m * n := Nat.gcd_mul_lcm m n
    have heq : Nat.gcd m n * a = m := by
      have h1 : Nat.gcd m n * (n * a) = m * n := ha_mul.symm ▸ hgm
      have h2 : (Nat.gcd m n * a) * n = m * n := by linarith
      exact Nat.eq_of_mul_eq_mul_right (by omega) h2
    exact ⟨Nat.gcd m n, by linarith⟩
  have hb_dvd_n : b ∣ n := by
    have hgn : Nat.gcd m n * L = m * n := Nat.gcd_mul_lcm m n
    have heq : Nat.gcd m n * b = n := by
      have h1 : Nat.gcd m n * (m * b) = m * n := hb_mul.symm ▸ hgn
      have h2 : (Nat.gcd m n * b) * m = n * m := by linarith
      exact Nat.eq_of_mul_eq_mul_right (by omega) h2
    exact ⟨Nat.gcd m n, by linarith⟩
  let p := a.minFac
  let q := b.minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
  have hp_le_a : p ≤ a := Nat.minFac_le (by omega)
  have hq_le_b : q ≤ b := Nat.minFac_le (by omega)
  have hm_mf_le_p : m.minFac ≤ p :=
    Nat.minFac_le_of_dvd hp_prime.two_le ((Nat.minFac_dvd a).trans ha_dvd_m)
  have hn_mf_le_q : n.minFac ≤ q :=
    Nat.minFac_le_of_dvd hq_prime.two_le ((Nat.minFac_dvd b).trans hb_dvd_n)
  have hm_gt := ssB_self_mul_minFac_gt hy hm
  have hn_gt := ssB_self_mul_minFac_gt hy hn
  rcases le_total p q with hpq | hqp
  · have : m * m.minFac ≤ m * b := Nat.mul_le_mul_left m (hm_mf_le_p.trans (hpq.trans hq_le_b))
    omega
  · have : n * n.minFac ≤ n * a := Nat.mul_le_mul_left n (hn_mf_le_q.trans (hqp.trans hp_le_a))
    omega

/-- Sifting `{1, …, N}` by `B(y) ∪ {p prime : y < p ≤ N}` leaves precisely `A(y)`! -/
private lemma unsieved_ssB_union_primes {y N : ℕ} (hy : 1 ≤ y) (hyN : y ≤ N) :
    (Finset.Icc 1 N).filter (fun m => ∀ s ∈ ssB y ∪ (Finset.Ioc y N).filter Nat.Prime, ¬ s ∣ m) =
      ssA y := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, ssA]
  constructor
  · intro ⟨⟨hm1, hmN⟩, hunsieved⟩
    have hFm : ssFun m ≤ y := by
      by_contra hgt
      push Not at hgt
      have hex : ∃ d, d ∣ m ∧ y < ssFun d := ⟨m, dvd_refl m, hgt⟩
      classical
      let d := Nat.find hex
      have hd_spec : d ∣ m ∧ y < ssFun d := Nat.find_spec hex
      have hd_min : ∀ k < d, ¬ (k ∣ m ∧ y < ssFun k) := fun k hk => Nat.find_min hex hk
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => by
        rw [h0] at hd_spec; exact absurd (zero_dvd_iff.mp hd_spec.1) (by omega))
      have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd1 : d = 1 := by omega
        rw [hd1, ssFun_one] at hd_spec; omega
      by_cases hdy : d ≤ y
      · have hd_in_B : d ∈ ssB y := by
          rw [ssB, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨hd2, hdy⟩, hd_spec.2, fun k hk hkd => ?_⟩
          have hkm : k ∣ m := (Nat.mem_divisors.mp hk).1.trans hd_spec.1
          by_contra hky; push Not at hky
          exact hd_min k hkd ⟨hkm, hky⟩
        exact hunsieved d (Or.inl hd_in_B) hd_spec.1
      · push Not at hdy
        let q := d.minFac
        have hqP : Nat.Prime q := Nat.minFac_prime (by omega)
        have hqd : q ∣ d := Nat.minFac_dvd d
        let d' := d / q
        have hmul : d' * q = d := Nat.div_mul_cancel hqd
        by_cases hd'1 : d' = 1
        · have hdq : d = q := by rw [← hmul, hd'1, one_mul]
          have hqN : q ≤ N := (Nat.le_of_dvd (by omega) (hdq ▸ hd_spec.1)).trans hmN
          exact hunsieved q (Or.inr ⟨Finset.mem_Ioc.mpr ⟨by omega, hqN⟩, hqP⟩) (hdq ▸ hd_spec.1)
        · have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.minFac_le (by omega)) hqP.pos
          have hd'2 : 2 ≤ d' := by omega
          have hd'_lt : d' < d := Nat.div_lt_self (by omega) hqP.one_lt
          have hd'_dvd : d' ∣ d := ⟨q, by linarith⟩
          have hFd' : ssFun d' ≤ y := by
            by_contra hky; push Not at hky
            exact hd_min d' hd'_lt ⟨hd'_dvd.trans hd_spec.1, hky⟩
          have hq_le_mf : q ≤ d'.minFac :=
            Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
              ((Nat.minFac_dvd d').trans hd'_dvd)
          have hd_le_Fd' : d ≤ ssFun d' := by
            calc d = d' * q := hmul.symm
              _ ≤ d' * d'.minFac := Nat.mul_le_mul_left d' hq_le_mf
              _ ≤ ssFun d' := ssFun_ge_of_dvd (by omega) (dvd_refl d') hd'2
          omega
    exact ⟨⟨hm1, (le_ssFun hm1).trans hFm⟩, hFm⟩
  · intro ⟨⟨hm1, hmy⟩, hFm⟩
    refine ⟨⟨hm1, hmy.trans hyN⟩, fun s hs hsm => ?_⟩
    rcases hs with hsB | hsP
    · have hs_gt : y < ssFun s := (Finset.mem_filter.mp hsB).2.1
      have hs1 : 1 ≤ s := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hsB).1).1; omega
      have := ssFun_mono_dvd hs1 hm1 hsm
      omega
    · have hsy : y < s := (Finset.mem_Ioc.mp hsP.1).1
      have hle : s ≤ m := Nat.le_of_dvd (by omega) hsm
      omega

/-- Tail summability of `S`-smooth reciprocals (from `smooth_recipSum_le` + `sSup`). -/
private lemma smooth_tail_small (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ y : ℕ,
      ∑ k ∈ (Finset.Ioc M y).filter (fun k => k.primeFactors ⊆ S), (1 : ℝ) / (k : ℝ) ≤ δ := by
  let f : ℕ → ℝ := fun N =>
    ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k.primeFactors ⊆ S), (1 : ℝ) / (k : ℝ)
  have hf_bdd : BddAbove (Set.range f) := by
    refine ⟨∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))⁻¹, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact smooth_recipSum_le S hS N
  have hf_ne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  let L := sSup (Set.range f)
  have hlt : L - δ < L := by linarith
  obtain ⟨_, ⟨M₀, rfl⟩, hM₀⟩ := exists_lt_of_lt_csSup hf_ne hlt
  let M := max M₀ 1
  refine ⟨M, le_max_right _ _, fun y => ?_⟩
  by_cases hMy : M ≤ y
  · have hsplit : f y = f M +
        ∑ k ∈ (Finset.Ioc M y).filter (fun k => k.primeFactors ⊆ S), (1 : ℝ) / (k : ℝ) := by
      have hunion : (Finset.Icc 1 y).filter (fun k => k.primeFactors ⊆ S) =
          (Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ S) ∪
          (Finset.Ioc M y).filter (fun k => k.primeFactors ⊆ S) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨h1, hy⟩, hpk⟩
          by_cases hkM : k ≤ M
          · exact Or.inl ⟨⟨h1, hkM⟩, hpk⟩
          · exact Or.inr ⟨⟨by omega, hy⟩, hpk⟩
        · rintro (⟨⟨h1, hkM⟩, hpk⟩ | ⟨⟨hMk, hy⟩, hpk⟩)
          · exact ⟨⟨h1, hkM.trans hMy⟩, hpk⟩
          · exact ⟨⟨by omega, hy⟩, hpk⟩
      have hdisj : Disjoint ((Finset.Icc 1 M).filter (fun k => k.primeFactors ⊆ S))
          ((Finset.Ioc M y).filter (fun k => k.primeFactors ⊆ S)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk1).1).2
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk2).1).1
        omega
      dsimp [f]
      rw [hunion, Finset.sum_union hdisj]
    have hfM_ge : f M₀ ≤ f M := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨hk.1.1, hk.1.2.trans (le_max_left _ _)⟩, hk.2⟩
    have hfy_le : f y ≤ L := le_csSup hf_bdd ⟨y, rfl⟩
    linarith
  · have hempty : Finset.Ioc M y = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty]; simp; linarith

/-- Exact count of integers coprime to `P` in `{1, …, m * P}` is `m * φ(P)`. -/
private lemma count_coprime_Icc_mul {P : ℕ} (hP : 1 ≤ P) (m : ℕ) :
    ((Finset.Icc 1 (m * P)).filter (fun t => Nat.Coprime t P)).card = m * Nat.totient P := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 ((k + 1) * P) =
        Finset.Icc 1 (k * P) ∪ Finset.Icc (k * P + 1) ((k + 1) * P) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union]
      have : (k + 1) * P = k * P + P := by ring
      omega
    have hdisj : Disjoint (Finset.Icc 1 (k * P)) (Finset.Icc (k * P + 1) ((k + 1) * P)) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      rw [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj), ih]
    have hblock : ((Finset.Icc (k * P + 1) ((k + 1) * P)).filter (fun t => Nat.Coprime t P)).card =
        Nat.totient P := by
      rw [Nat.totient_eq_card_coprime]
      refine Finset.card_bij (fun t _ => t % P) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht ⊢
        refine ⟨Finset.mem_range.mpr (Nat.mod_lt t (by omega)), ?_⟩
        rw [Nat.coprime_comm]
        have h1 : Nat.Coprime (t % P + P * (t / P)) P := by
          rw [Nat.mod_add_div]; exact ht.2
        rwa [Nat.coprime_add_mul_left_left] at h1
      · intro a ha b hb hab
        rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
        have hlen : (k + 1) * P = k * P + P := by ring
        by_cases ha0 : a % P = 0
        · have ha_eq : a = (k + 1) * P := by
            have hdvd : P ∣ a := Nat.dvd_of_mod_eq_zero ha0
            obtain ⟨q, rfl⟩ := hdvd
            have hq1 : k < q := by nlinarith
            have hq2 : q ≤ k + 1 := by nlinarith
            have : q = k + 1 := by omega
            subst this; ring
          have hb0 : b % P = 0 := hab ▸ ha0
          have hb_eq : b = (k + 1) * P := by
            have hdvd : P ∣ b := Nat.dvd_of_mod_eq_zero hb0
            obtain ⟨q, rfl⟩ := hdvd
            have hq1 : k < q := by nlinarith
            have hq2 : q ≤ k + 1 := by nlinarith
            have : q = k + 1 := by omega
            subst this; ring
          rw [ha_eq, hb_eq]
        · have hb0 : b % P ≠ 0 := hab ▸ ha0
          have hb_lt : b < (k + 1) * P := by
            by_contra hge
            have hb_eq : b = (k + 1) * P := by omega
            rw [hb_eq, Nat.mul_mod_left] at hb0; exact hb0 rfl
          have ha_lt : a < (k + 1) * P := by
            by_contra hge
            have ha_eq : a = (k + 1) * P := by omega
            rw [ha_eq, Nat.mul_mod_left] at ha0; exact ha0 rfl
          have hda : a / P = k := by
            apply le_antisymm
            · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr ha_lt)
            · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have hdb : b / P = k := by
            apply le_antisymm
            · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr hb_lt)
            · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have h1 := Nat.div_add_mod a P
          have h2 := Nat.div_add_mod b P
          rw [hda] at h1; rw [hdb, ← hab] at h2; omega
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        by_cases hr0 : r = 0
        · refine ⟨(k + 1) * P, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, le_refl _⟩, ?_⟩, ?_⟩
          · rw [hr0] at hr
            have hP1 : P = 1 := by simpa using hr.2
            simp [hP1]
          · rw [Nat.mul_mod_left, hr0]
        · refine ⟨k * P + r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩, ?_⟩, ?_⟩
          · rw [add_comm, mul_comm]
            exact (Nat.coprime_add_mul_left_left r P k).mpr hr.2.symm
          · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
    rw [hblock]; ring

/-- Euler's totient formula for a squarefree product of primes: `φ(∏ p) = (∏ p) * ∏ (1 - 1/p)`. -/
private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (Nat.totient (∏ p ∈ S, p) : ℝ) =
      ((∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hpP : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hsP : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqP := hsP q hq
      exact hpP.coprime_iff_not_dvd.mpr fun hdvd =>
        hp ((hqP.eq_one_or_self_of_dvd p hdvd).resolve_left hpP.ne_one ▸ hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hpP]
    rw [Nat.cast_mul, Nat.cast_mul, ih hsP]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpP.ne_zero
    have hfac : ((p - 1 : ℕ) : ℝ) = (p : ℝ) * (1 - (1 : ℝ) / (p : ℝ)) := by
      rw [Nat.cast_sub hpP.one_le, Nat.cast_one]
      field_simp
    rw [hfac]; ring

/-- Elementary CRT product count on `Icc 1 (A * B)` for coprime moduli `A, B ≥ 1`. -/
private lemma crt_card_mul {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hcop : Nat.Coprime A B)
    (SA : Finset ℕ) (hSA : SA ⊆ Finset.Icc 1 A)
    (SB : Finset ℕ) (hSB : SB ⊆ Finset.Icc 1 B) :
    ((Finset.Icc 1 (A * B)).filter
      (fun r => (r - 1) % A + 1 ∈ SA ∧ (r - 1) % B + 1 ∈ SB)).card = SA.card * SB.card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun r _ => ((r - 1) % A + 1, (r - 1) % B + 1)) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr
    exact Finset.mem_product.mpr hr.2
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
    have h1 : (r₁ - 1) % A = (r₂ - 1) % A := by
      have := congrArg Prod.fst heq; dsimp only at this; omega
    have h2 : (r₁ - 1) % B = (r₂ - 1) % B := by
      have := congrArg Prod.snd heq; dsimp only at this; omega
    have hmod : (r₁ - 1) ≡ (r₂ - 1) [MOD A * B] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    have hlt1 : r₁ - 1 < A * B := by omega
    have hlt2 : r₂ - 1 < A * B := by omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
    omega
  · intro ⟨a, b⟩ hab
    rw [Finset.mem_product] at hab
    have ha := Finset.mem_Icc.mp (hSA hab.1)
    have hb := Finset.mem_Icc.mp (hSB hab.2)
    let x := (Nat.chineseRemainder hcop (a - 1) (b - 1)).val % (A * B)
    have hx_lt : x < A * B := Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))
    have hxA : x % A = a - 1 := by
      have h1 : x ≡ (Nat.chineseRemainder hcop (a - 1) (b - 1)).val [MOD A] :=
        (Nat.mod_modEq _ (A * B)).of_dvd (dvd_mul_right A B)
      have h2 := (Nat.chineseRemainder hcop (a - 1) (b - 1)).property.1
      have h3 := h1.trans h2
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : a - 1 < A)] at h3
      exact h3
    have hxB : x % B = b - 1 := by
      have h1 : x ≡ (Nat.chineseRemainder hcop (a - 1) (b - 1)).val [MOD B] :=
        (Nat.mod_modEq _ (A * B)).of_dvd (dvd_mul_left B A)
      have h2 := (Nat.chineseRemainder hcop (a - 1) (b - 1)).property.2
      have h3 := h1.trans h2
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : b - 1 < B)] at h3
      exact h3
    refine ⟨x + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · simp only [Nat.add_sub_cancel, hxA, hxB]
      rw [Nat.sub_add_cancel ha.1, Nat.sub_add_cancel hb.1]
      exact hab
    · ext
      · simp only [Nat.add_sub_cancel, hxA]; omega
      · simp only [Nat.add_sub_cancel, hxB]; omega

/-- Counting integers in `Icc 1 y` matching a periodic residue set `Bad ⊆ Icc 1 D`. -/
private lemma count_periodic_le {D : ℕ} (hD : 1 ≤ D) (Bad : Finset ℕ) (hBad : Bad ⊆ Finset.Icc 1 D)
    (y : ℕ) :
    ((Finset.Icc 1 y).filter (fun n => (n - 1) % D + 1 ∈ Bad)).card ≤
      (y / D + 1) * Bad.card := by
  let S := (Finset.Icc 1 y).filter (fun n => (n - 1) % D + 1 ∈ Bad)
  have hsub : S ⊆ (Finset.Icc 1 ((y / D + 1) * D)).filter (fun n => (n - 1) % D + 1 ∈ Bad) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨⟨hn.1.1, ?_⟩, hn.2⟩
    have := Nat.lt_mul_div_succ y (by omega : 0 < D)
    rw [mul_comm] at this; omega
  refine (Finset.card_le_card hsub).trans ?_
  have hmul : ∀ m : ℕ, ((Finset.Icc 1 (m * D)).filter (fun n => (n - 1) % D + 1 ∈ Bad)).card =
      m * Bad.card := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hsp : Finset.Icc 1 ((k + 1) * D) =
          Finset.Icc 1 (k * D) ∪ Finset.Icc (k * D + 1) ((k + 1) * D) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_union]
        have : (k + 1) * D = k * D + D := by ring
        omega
      have hdj : Disjoint (Finset.Icc 1 (k * D)) (Finset.Icc (k * D + 1) ((k + 1) * D)) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        rw [Finset.mem_Icc] at h1 h2; omega
      rw [hsp, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdj), ih]
      have hbl : ((Finset.Icc (k * D + 1) ((k + 1) * D)).filter
          (fun n => (n - 1) % D + 1 ∈ Bad)).card = Bad.card := by
        refine Finset.card_bij (fun n _ => (n - 1) % D + 1) ?_ ?_ ?_
        · intro n hn; exact (Finset.mem_filter.mp hn).2
        · intro a ha b hb hab
          rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
          have h1 : (a - 1) % D = (b - 1) % D := by omega
          have hda : (a - 1) / D = k := by
            apply le_antisymm
            · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by
                have : a - 1 < (k + 1) * D := by omega
                simpa [Nat.succ_eq_add_one] using this))
            · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have hdb : (b - 1) / D = k := by
            apply le_antisymm
            · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by
                have : b - 1 < (k + 1) * D := by omega
                simpa [Nat.succ_eq_add_one] using this))
            · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have ea := Nat.div_add_mod (a - 1) D
          have eb := Nat.div_add_mod (b - 1) D
          rw [hda] at ea; rw [hdb, ← h1] at eb; omega
        · intro r hr
          have hrI := Finset.mem_Icc.mp (hBad hr)
          refine ⟨k * D + r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩, ?_⟩, ?_⟩
          · have hsub1 : k * D + r - 1 = k * D + (r - 1) := by omega
            rw [hsub1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : r - 1 < D)]
            simpa [Nat.sub_add_cancel hrI.1] using hr
          · have hsub1 : k * D + r - 1 = k * D + (r - 1) := by omega
            rw [hsub1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : r - 1 < D)]
            omega
      rw [hbl]; ring
  rw [hmul]

/-- The `S`-part of a positive integer `n`: `∏_{p ∈ S} p^{v_p(n)}`. -/
private def partOn (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ S, p ^ (n.factorization p)

private lemma partOn_dvd {S : Finset ℕ} {n : ℕ} (hn : n ≠ 0) : partOn S n ∣ n := by
  have h1 := (Nat.prod_factorization_pow_eq_self hn).symm
  rw [Finsupp.prod] at h1
  have hsub : partOn S n = ∏ p ∈ S ∩ n.factorization.support, p ^ (n.factorization p) := by
    dsimp [partOn]
    refine (Finset.prod_subset Finset.inter_subset_left ?_).symm
    intro p hp hpnot
    have h0 : n.factorization p = 0 := by
      by_contra hne
      exact hpnot (Finset.mem_inter.mpr ⟨hp, Finsupp.mem_support_iff.mpr hne⟩)
    rw [h0, pow_zero]
  rw [hsub]
  have hdvd : (∏ p ∈ S ∩ n.factorization.support, p ^ (n.factorization p)) ∣
      (∏ p ∈ n.factorization.support, p ^ (n.factorization p)) :=
    Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right
  rwa [← h1] at hdvd

/-- Exact count of multiples of `a ≥ 1` in `{1, …, y}` is `y / a`. -/
private lemma card_Icc_dvd {y a : ℕ} (ha : 1 ≤ a) :
    ((Finset.Icc 1 y).filter (fun n => a ∣ n)).card = y / a := by
  have hcard : (Finset.Icc 1 (y / a)).card = y / a := by simp
  rw [← hcard]
  refine Finset.card_bij (fun n _ => n / a) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) (by omega),
      Nat.div_le_div_right hn.1.2⟩
  · intro n₁ h₁ n₂ h₂ heq
    rw [Finset.mem_filter] at h₁ h₂
    calc n₁ = (n₁ / a) * a := (Nat.div_mul_cancel h₁.2).symm
      _ = (n₂ / a) * a := by rw [heq]
      _ = n₂ := Nat.div_mul_cancel h₂.2
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨k * a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
      (Nat.mul_le_mul_right a hk.2).trans (Nat.div_mul_le_self y a)⟩,
      dvd_mul_left a k⟩, Nat.mul_div_cancel k (by omega)⟩

private lemma partOn_primeFactors_subset {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    (partOn S n).primeFactors ⊆ S := by
  intro q hq
  rw [Nat.mem_primeFactors] at hq
  dsimp [partOn] at hq
  obtain ⟨p, hpS, hqp⟩ := (hq.1.prime.dvd_finsetProd_iff (fun p => p ^ (n.factorization p))).mp hq.2.1
  have hq_dvd_p : q ∣ p := hq.1.dvd_of_dvd_pow hqp
  have hpP : Nat.Prime p := hS p hpS
  have heq : q = p := (hpP.eq_one_or_self_of_dvd q hq_dvd_p).resolve_left hq.1.ne_one
  exact heq ▸ hpS

private lemma partOn_pos {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ) : 0 < partOn S n :=
  Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _

private lemma partOn_union_disjoint {S₁ S₂ : Finset ℕ} (hdj : Disjoint S₁ S₂) (n : ℕ) :
    partOn (S₁ ∪ S₂) n = partOn S₁ n * partOn S₂ n :=
  Finset.prod_union hdj

/-- Every positive `n` factors as `partOn (primes ≤ T) n * b` where every prime factor of `b` is `> T`. -/
private lemma smooth_rough_factor {T n : ℕ} (hn : 1 ≤ n) :
    let a := partOn ((Finset.Icc 1 T).filter Nat.Prime) n
    a ∣ n ∧ ∀ p ∈ (n / a).primeFactors, T < p := by
  intro a
  have ha_dvd : a ∣ n := partOn_dvd (by omega)
  refine ⟨ha_dvd, fun p hp => ?_⟩
  rw [Nat.mem_primeFactors] at hp
  by_contra hle; push Not at hle
  have hpS : p ∈ (Finset.Icc 1 T).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1.one_le, hle⟩, hp.1⟩
  have hpe_dvd_a : p ^ (n.factorization p) ∣ a :=
    Finset.dvd_prod_of_mem (fun q => q ^ (n.factorization q)) hpS
  have hp_dvd_div : p ∣ n / a := hp.2.1
  have hpe1_dvd_n : p ^ (n.factorization p + 1) ∣ n := by
    have hmul : (n / a) * a = n := Nat.div_mul_cancel ha_dvd
    obtain ⟨t, ht⟩ := hp_dvd_div
    obtain ⟨u, hu⟩ := hpe_dvd_a
    refine ⟨t * u, ?_⟩
    calc n = (n / a) * a := hmul.symm
      _ = (p * t) * (p ^ (n.factorization p) * u) := by rw [ht, hu]
      _ = p ^ (n.factorization p + 1) * (t * u) := by rw [pow_succ]; ring
  have hle_fac := (hp.1.pow_dvd_iff_le_factorization (by omega)).mp hpe1_dvd_n
  omega

/-- Single-scale CRT density lemma: given any `T_prev ≥ 1`, `M_prev ≥ 1`, and `ε > 0`, there exist
`T > T_prev`, modulus `D ≥ 1` supported solely on primes in `(T_prev, T]`, and a residue set
`Good ⊆ Icc 1 D` with density `≥ c₀` (absolute constant independent of `T_prev, M_prev, ε`) such that
every `n ≥ 1` with `(n - 1) % D + 1 ∈ Good` has its `(T_prev, T]`-part `≤ √T`, while
`M_prev * √T ≤ ε * T`. -/
private lemma single_scale_crt_density :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧
      ∀ (T_prev M_prev : ℕ) (ε : ℝ), 1 ≤ T_prev → 1 ≤ M_prev → 0 < ε →
        ∃ (T D : ℕ) (Good : Finset ℕ),
          T_prev < T ∧ 1 ≤ D ∧
          D.primeFactors ⊆ (Finset.Ioc T_prev T).filter Nat.Prime ∧
          Good ⊆ Finset.Icc 1 D ∧
          ((M_prev * Nat.sqrt T : ℕ) : ℝ) ≤ ε * (T : ℝ) ∧
          (∀ n : ℕ, 1 ≤ n → (n - 1) % D + 1 ∈ Good →
            partOn ((Finset.Ioc T_prev T).filter Nat.Prime) n ≤ Nat.sqrt T) ∧
          c₀ * (D : ℝ) ≤ (Good.card : ℝ) := by
  obtain ⟨c_m, hc_m_pos, hc_m⟩ := prod_one_sub_inv_prime_ge
  let c₀ := min (c_m / 16) (1 / 2)
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by norm_num)
  have hc₀_lt1 : c₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨c₀, hc₀_pos, hc₀_lt1, fun T_prev M_prev ε hTp hMp hε => ?_⟩
  let Q_prev := ∏ p ∈ (Finset.Icc 1 T_prev).filter Nat.Prime, p
  have hQp_pos : 1 ≤ Q_prev :=
    Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  -- Pick `T` huge enough for all bounds simultaneously!
  let B₁ : ℕ := Nat.ceil ((M_prev : ℝ) / ε) + 2
  let B₂ : ℕ := (4 * Q_prev) ^ 4 + 100
  let B₃ : ℕ := 2 ^ 20
  let T : ℕ := max (max (B₁ ^ 2) B₂) (max B₃ (T_prev + 2))
  have hT_gt : T_prev < T := by
    have : T_prev + 2 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    omega
  have hT_ge_B1 : B₁ ^ 2 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hT_ge_B2 : B₂ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT_ge_B3 : B₃ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT_ge2 : 2 ≤ T := by
    have : 2 ^ 20 ≤ T := hT_ge_B3; omega
  let R := Nat.sqrt T
  have hR_sq_le : R * R ≤ T := Nat.sqrt_le T
  have hR_ge : (4 * Q_prev) ^ 2 ≤ R := by
    rw [Nat.le_sqrt]
    have : (4 * Q_prev) ^ 2 * (4 * Q_prev) ^ 2 = (4 * Q_prev) ^ 4 := by ring
    omega
  have hR_pos : 1 ≤ R := by nlinarith
  have hM_sqrt_le : ((M_prev * R : ℕ) : ℝ) ≤ ε * (T : ℝ) := by
    have hB1_ge : (M_prev : ℝ) / ε ≤ (B₁ : ℝ) := by
      have := Nat.le_ceil ((M_prev : ℝ) / ε)
      have : (Nat.ceil ((M_prev : ℝ) / ε) : ℝ) ≤ (B₁ : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ B₁)
      linarith
    have hR_le_sqrt : (R : ℝ) ≤ Real.sqrt (T : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast (show R ^ 2 ≤ T by rw [sq]; exact hR_sq_le)
    have hB1_le_sqrt : (B₁ : ℝ) ≤ Real.sqrt (T : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast hT_ge_B1
    have h1 : (M_prev : ℝ) ≤ ε * (B₁ : ℝ) := by
      have := (div_le_iff₀ hε).mp hB1_ge; linarith
    have h2 : (M_prev : ℝ) * (R : ℝ) ≤ ε * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by
      have h3 : (M_prev : ℝ) * (R : ℝ) ≤ (ε * (B₁ : ℝ)) * Real.sqrt (T : ℝ) :=
        mul_le_mul h1 hR_le_sqrt (by positivity) (by positivity)
      have h4 : (ε * (B₁ : ℝ)) * Real.sqrt (T : ℝ) ≤ ε * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hB1_le_sqrt (Real.sqrt_nonneg _)) (le_of_lt hε)
      exact h3.trans h4
    rw [Real.mul_self_sqrt (by positivity)] at h2
    exact_mod_cast h2
  -- Define prime set `P_int = (T_prev, T]` and modulus `D = ∏_{p ∈ P_int} p^{R + 1}`!
  let P_int := (Finset.Ioc T_prev T).filter Nat.Prime
  let D := ∏ p ∈ P_int, p ^ (R + 1)
  have hD_pos : 1 ≤ D :=
    Nat.succ_le_of_lt (Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)
  have hD_pf : D.primeFactors ⊆ P_int := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    obtain ⟨p, hp, hqp⟩ := (hq.1.prime.dvd_finsetProd_iff (fun p => p ^ (R + 1))).mp hq.2.1
    have hq_dvd_p : q ∣ p := hq.1.dvd_of_dvd_pow hqp
    have hpP := (Finset.mem_filter.mp hp).2
    have heq := (hpP.eq_one_or_self_of_dvd q hq_dvd_p).resolve_left hq.1.ne_one
    exact heq ▸ hp
  -- Define `Good = { r ∈ Icc 1 D : partOn P_int r ≤ R }`!
  let Good := (Finset.Icc 1 D).filter (fun r => partOn P_int r ≤ R)
  have hGood_sub : Good ⊆ Finset.Icc 1 D := Finset.filter_subset _ _
  -- Check periodicity: if `r = (n - 1) % D + 1 ∈ Good` (`n ≥ 1`), then `partOn P_int n = partOn P_int r ≤ R`!
  have hperiod : ∀ n : ℕ, 1 ≤ n → (n - 1) % D + 1 ∈ Good → partOn P_int n ≤ R := by
    intro n hn hr_mem
    let r := (n - 1) % D + 1
    have hr_le : partOn P_int r ≤ R := (Finset.mem_filter.mp hr_mem).2
    have hr_pos : 1 ≤ r := by omega
    have hmod : n ≡ r [MOD D] := by
      have h1 : n - 1 ≡ (n - 1) % D [MOD D] := (Nat.mod_modEq (n - 1) D).symm
      have h2 := h1.add_right 1
      rwa [Nat.sub_add_cancel hn] at h2
    have hfac_eq : ∀ p ∈ P_int, n.factorization p = r.factorization p := by
      intro p hp
      have hpP : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have hpe_le : p ^ (r.factorization p) ≤ R := by
        have h1 : p ^ (r.factorization p) ∣ partOn P_int r :=
          Finset.dvd_prod_of_mem (fun q => q ^ (r.factorization q)) hp
        exact (Nat.le_of_dvd (partOn_pos (fun q hq => (Finset.mem_filter.mp hq).2) r) h1).trans hr_le
      have hrf_lt : r.factorization p < R + 1 := by
        have h2 : r.factorization p < 2 ^ (r.factorization p) := Nat.lt_two_pow_self
        have h3 : 2 ^ (r.factorization p) ≤ p ^ (r.factorization p) :=
          Nat.pow_le_pow_left hpP.two_le _
        omega
      have hpD : p ^ (R + 1) ∣ D := Finset.dvd_prod_of_mem (fun q => q ^ (R + 1)) hp
      have hmod_p : n ≡ r [MOD p ^ (R + 1)] := hmod.of_dvd hpD
      have hle1 : r.factorization p ≤ n.factorization p := by
        rw [← hpP.pow_dvd_iff_le_factorization (by omega)]
        have hdvd_r : p ^ (r.factorization p) ∣ r := Nat.ordProj_dvd r p
        have hmod_e : n ≡ r [MOD p ^ (r.factorization p)] :=
          hmod_p.of_dvd (Nat.pow_dvd_pow p (by omega))
        exact (Nat.dvd_iff_mod_eq_zero.mpr (by rw [hmod_e, Nat.dvd_iff_mod_eq_zero.mp hdvd_r]))
      have hle2 : n.factorization p ≤ r.factorization p := by
        by_contra hgt; push Not at hgt
        have hdvd_n : p ^ (r.factorization p + 1) ∣ n :=
          (hpP.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
        have hmod_e : n ≡ r [MOD p ^ (r.factorization p + 1)] :=
          hmod_p.of_dvd (Nat.pow_dvd_pow p (by omega))
        have hdvd_r : p ^ (r.factorization p + 1) ∣ r :=
          Nat.dvd_iff_mod_eq_zero.mpr (by rw [← hmod_e, Nat.dvd_iff_mod_eq_zero.mp hdvd_n])
        have := (hpP.pow_dvd_iff_le_factorization (by omega)).mp hdvd_r
        omega
      omega
    have hpart_eq : partOn P_int n = partOn P_int r :=
      Finset.prod_congr rfl fun p hp => by rw [hfac_eq p hp]
    rw [hpart_eq]; exact hr_le
  -- Lower bound `Good.card`: sum exact fiber sizes `{r ∈ Icc 1 D : partOn P_int r = u}` over `u ∈ U_set`!
  let U_set := (Finset.Icc 1 R).filter (fun u => Nat.Coprime u Q_prev)
  have hU_pf : ∀ u ∈ U_set, u.primeFactors ⊆ P_int := by
    intro u hu p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    rw [Nat.mem_primeFactors] at hp
    have hp_le_R : p ≤ R := (Nat.le_of_dvd (by omega) hp.2.1).trans hu.1.2
    have hp_le_T : p ≤ T := hp_le_R.trans (Nat.sqrt_le_self T)
    have hp_gt : T_prev < p := by
      by_contra hle; push Not at hle
      have hp_dvd_Qp : p ∣ Q_prev :=
        Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1.one_le, hle⟩, hp.1⟩)
      have hp_dvd_gcd : p ∣ Nat.gcd u Q_prev := Nat.dvd_gcd hp.2.1 hp_dvd_Qp
      rw [hu.2.gcd_eq_one] at hp_dvd_gcd
      exact hp.1.not_dvd_one hp_dvd_gcd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt, hp_le_T⟩, hp.1⟩
  let P_prod := ∏ p ∈ P_int, p
  have hP_prod_pos : 1 ≤ P_prod :=
    Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  -- Exact count for each `u ∈ U_set`: `|{r ∈ Icc 1 D : partOn P_int r = u}| = (D / (u * P_prod)) * φ(P_prod)`!
  have hfiber_card : ∀ u ∈ U_set,
      (((Finset.Icc 1 D).filter (fun r => partOn P_int r = u)).card : ℝ) =
        (D : ℝ) * ((1 : ℝ) / (u : ℝ)) * ∏ p ∈ P_int, (1 - (1 : ℝ) / (p : ℝ)) := by
    intro u hu
    have hu_pos : 1 ≤ u := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).1
    have hu_le_R : u ≤ R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1).2
    have hu_pf := hU_pf u hu
    have hu_prod_dvd : u * P_prod ∣ D := by
      have hu_eq : u = ∏ p ∈ P_int, p ^ (u.factorization p) := by
        have h1 := (Nat.prod_factorization_pow_eq_self (by omega : u ≠ 0)).symm
        rw [Finsupp.prod] at h1
        conv_lhs => rw [h1]
        refine Finset.prod_subset (fun p hp => hu_pf (Nat.support_factorization u ▸ hp)) ?_
        intro p _ hpnot
        have h0 : u.factorization p = 0 := by
          by_contra hne; exact hpnot (Finsupp.mem_support_iff.mpr hne)
        rw [h0, pow_zero]
      have hmul_eq : u * P_prod = ∏ p ∈ P_int, p ^ (u.factorization p + 1) := by
        conv_lhs => rw [hu_eq]
        dsimp [P_prod]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ => (pow_succ p _).symm
      rw [hmul_eq]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hpP := (Finset.mem_filter.mp hp).2
      have hfac_le : u.factorization p ≤ R := by
        have h1 : p ^ (u.factorization p) ≤ u :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd u p)
        have h2 : u.factorization p < 2 ^ (u.factorization p) := Nat.lt_two_pow_self
        have h3 : 2 ^ (u.factorization p) ≤ p ^ (u.factorization p) :=
          Nat.pow_le_pow_left hpP.two_le _
        omega
      exact Nat.pow_dvd_pow p (by omega)
    let m := D / (u * P_prod)
    have hm_mul : m * (u * P_prod) = D := Nat.div_mul_cancel hu_prod_dvd
    have hbij : ((Finset.Icc 1 D).filter (fun r => partOn P_int r = u)).card =
        ((Finset.Icc 1 (m * P_prod)).filter (fun t => Nat.Coprime t P_prod)).card := by
      refine Finset.card_bij (fun r _ => r / u) ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
        have hu_dvd_r : u ∣ r := hr.2 ▸ partOn_dvd (by omega)
        have ht_pos : 1 ≤ r / u := Nat.div_pos (Nat.le_of_dvd (by omega) hu_dvd_r) (by omega)
        have ht_le : r / u ≤ m * P_prod := by
          rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
          have : u * (m * P_prod) = D := by linarith
          omega
        refine ⟨⟨ht_pos, ht_le⟩, ?_⟩
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hpP := (Finset.mem_filter.mp hp).2
        rw [Nat.coprime_comm]
        refine hpP.coprime_iff_not_dvd.mpr fun hp_dvd => ?_
        have hfac_eq : r.factorization p = u.factorization p := by
          have h1 : p ^ (r.factorization p) ∣ u := hr.2 ▸ Finset.dvd_prod_of_mem (fun q => q ^ (r.factorization q)) hp
          have h2 : r.factorization p ≤ u.factorization p :=
            (hpP.pow_dvd_iff_le_factorization (by omega)).mp h1
          have h3 : u.factorization p ≤ r.factorization p :=
            (hpP.pow_dvd_iff_le_factorization (by omega)).mp ((Nat.ordProj_dvd u p).trans hu_dvd_r)
          omega
        have hpe1 : p ^ (r.factorization p + 1) ∣ r := by
          obtain ⟨k, hk⟩ := hp_dvd
          obtain ⟨j, hj⟩ := Nat.ordProj_dvd u p
          have hmul_r := Nat.div_mul_cancel hu_dvd_r
          refine ⟨k * j, ?_⟩
          have h1 : (r / u) * u = (p * k) * (p ^ (u.factorization p) * j) := by
            congr 1
          calc r = (r / u) * u := hmul_r.symm
            _ = (p * k) * (p ^ (u.factorization p) * j) := h1
            _ = p ^ (r.factorization p + 1) * (k * j) := by rw [hfac_eq, pow_succ]; ring
        have := (hpP.pow_dvd_iff_le_factorization (by omega)).mp hpe1
        omega
      · intro r₁ hr₁ r₂ hr₂ heq
        rw [Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
        have h1 : u ∣ r₁ := hr₁.2 ▸ partOn_dvd (by omega)
        have h2 : u ∣ r₂ := hr₂.2 ▸ partOn_dvd (by omega)
        calc r₁ = (r₁ / u) * u := (Nat.div_mul_cancel h1).symm
          _ = (r₂ / u) * u := by rw [heq]
          _ = r₂ := Nat.div_mul_cancel h2
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_Icc] at ht
        refine ⟨t * u, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩, ?_⟩,
          Nat.mul_div_cancel t (by omega)⟩
        have hfac : ∀ p ∈ P_int, (t * u).factorization p = u.factorization p := by
          intro p hp
          have hpP := (Finset.mem_filter.mp hp).2
          rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
          have htp : t.factorization p = 0 := by
            apply Nat.factorization_eq_zero_of_not_dvd
            intro hpd
            have hp_dvd_P : p ∣ P_prod := Finset.dvd_prod_of_mem id hp
            have h1 : p ∣ Nat.gcd t P_prod := Nat.dvd_gcd hpd hp_dvd_P
            rw [ht.2.gcd_eq_one] at h1
            exact hpP.not_dvd_one h1
          omega
        dsimp [partOn]
        have hprod_eq : ∏ p ∈ P_int, p ^ (t * u).factorization p =
            ∏ p ∈ P_int, p ^ u.factorization p :=
          Finset.prod_congr rfl fun p hp => by rw [hfac p hp]
        rw [hprod_eq]
        have h1 := (Nat.prod_factorization_pow_eq_self (by omega : u ≠ 0)).symm
        rw [Finsupp.prod] at h1
        conv_rhs => rw [h1]
        refine (Finset.prod_subset (fun p hp => hu_pf (Nat.support_factorization u ▸ hp)) ?_).symm
        intro p _ hpnot
        have h0 : u.factorization p = 0 := by
          by_contra hne; exact hpnot (Finsupp.mem_support_iff.mpr hne)
        rw [h0, pow_zero]
    rw [hbij, count_coprime_Icc_mul hP_prod_pos m]
    rw [Nat.cast_mul]
    have htotP := totient_prod_primes P_int (fun p hp => (Finset.mem_filter.mp hp).2)
    change (m : ℝ) * (Nat.totient P_prod : ℝ) = _
    rw [show (Nat.totient P_prod : ℝ) = (P_prod : ℝ) * ∏ p ∈ P_int, (1 - (1 : ℝ) / (p : ℝ)) from htotP]
    have hD_cast : (D : ℝ) = (m : ℝ) * (u : ℝ) * (P_prod : ℝ) := by
      have : D = m * u * P_prod := by linarith
      exact_mod_cast this
    have hu_ne : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hD_cast]; field_simp
  -- Sum over `u ∈ U_set` (pairwise disjoint subsets of `Good`):
  have hGood_ge_sum :
      (D : ℝ) * (∏ p ∈ P_int, (1 - (1 : ℝ) / (p : ℝ))) * ∑ u ∈ U_set, (1 : ℝ) / (u : ℝ) ≤
        (Good.card : ℝ) := by
    have hsub_u : U_set.biUnion (fun u => (Finset.Icc 1 D).filter (fun r => partOn P_int r = u)) ⊆ Good := by
      intro r hr
      obtain ⟨u, hu, hru⟩ := Finset.mem_biUnion.mp hr
      rw [Finset.mem_filter] at hru hu ⊢
      exact ⟨hru.1, hru.2.symm ▸ (Finset.mem_Icc.mp hu.1).2⟩
    have hpw : Set.PairwiseDisjoint (U_set : Set ℕ)
        (fun u => (Finset.Icc 1 D).filter (fun r => partOn P_int r = u)) := by
      intro u₁ _ u₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      exact hne ((Finset.mem_filter.mp hr₁).2.symm.trans (Finset.mem_filter.mp hr₂).2)
    have hcard_ge : ∑ u ∈ U_set, ((Finset.Icc 1 D).filter (fun r => partOn P_int r = u)).card ≤
        Good.card := by
      rw [← Finset.card_biUnion hpw]
      exact Finset.card_le_card hsub_u
    have hcast : ∑ u ∈ U_set,
        (((Finset.Icc 1 D).filter (fun r => partOn P_int r = u)).card : ℝ) ≤ (Good.card : ℝ) := by
      exact_mod_cast hcard_ge
    have heq : ∑ u ∈ U_set,
        (((Finset.Icc 1 D).filter (fun r => partOn P_int r = u)).card : ℝ) =
        (D : ℝ) * (∏ p ∈ P_int, (1 - (1 : ℝ) / (p : ℝ))) * ∑ u ∈ U_set, (1 : ℝ) / (u : ℝ) := by
      rw [Finset.sum_congr rfl hfiber_card, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    linarith
  -- Lower bound `∑_{u ∈ U_set} 1/u` by summing over `L = R / Q_prev` full blocks of length `Q_prev`!
  let L := R / Q_prev
  have hL_ge : 16 * Q_prev ≤ L := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : (16 * Q_prev) * Q_prev = (4 * Q_prev) ^ 2 := by ring
    omega
  have hL_ge2 : 2 ≤ L := by omega
  have hU_sum_ge :
      (∏ p ∈ (Finset.Icc 1 T_prev).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))) *
        (Real.log (L : ℝ) - 1) ≤ ∑ u ∈ U_set, (1 : ℝ) / (u : ℝ) := by
    -- In each block `j ∈ {1, …, L - 1}`, all `φ(Q_prev)` coprime elements in `(j * Q_prev, (j+1) * Q_prev]`
    -- have `1 / u ≥ 1 / ((j + 1) * Q_prev)`!
    have hblock_ge : ∀ j ∈ Finset.Icc 1 (L - 1),
        (Nat.totient Q_prev : ℝ) / (((j + 1) * Q_prev : ℕ) : ℝ) ≤
          ∑ u ∈ (Finset.Icc (j * Q_prev + 1) ((j + 1) * Q_prev)).filter (fun u => Nat.Coprime u Q_prev),
            (1 : ℝ) / (u : ℝ) := by
      intro j hj
      have hcard_bl : ((Finset.Icc (j * Q_prev + 1) ((j + 1) * Q_prev)).filter
          (fun u => Nat.Coprime u Q_prev)).card = Nat.totient Q_prev := by
        have h1 := count_coprime_Icc_mul hQp_pos (j + 1)
        have h2 := count_coprime_Icc_mul hQp_pos j
        have hsp : Finset.Icc 1 ((j + 1) * Q_prev) =
            Finset.Icc 1 (j * Q_prev) ∪ Finset.Icc (j * Q_prev + 1) ((j + 1) * Q_prev) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_union]
          have : (j + 1) * Q_prev = j * Q_prev + Q_prev := by ring
          omega
        have hdj : Disjoint (Finset.Icc 1 (j * Q_prev))
            (Finset.Icc (j * Q_prev + 1) ((j + 1) * Q_prev)) := by
          rw [Finset.disjoint_left]; intro t h1 h2
          rw [Finset.mem_Icc] at h1 h2; omega
        rw [hsp, Finset.filter_union, Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter hdj), h2] at h1
        have : (j + 1) * Nat.totient Q_prev = j * Nat.totient Q_prev + Nat.totient Q_prev := by ring
        omega
      calc (Nat.totient Q_prev : ℝ) / (((j + 1) * Q_prev : ℕ) : ℝ)
          = ∑ _u ∈ (Finset.Icc (j * Q_prev + 1) ((j + 1) * Q_prev)).filter (fun u => Nat.Coprime u Q_prev),
              (1 : ℝ) / (((j + 1) * Q_prev : ℕ) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_bl, mul_one_div]
        _ ≤ ∑ u ∈ (Finset.Icc (j * Q_prev + 1) ((j + 1) * Q_prev)).filter (fun u => Nat.Coprime u Q_prev),
              (1 : ℝ) / (u : ℝ) := by
            refine Finset.sum_le_sum fun u hu => ?_
            have huI := Finset.mem_Icc.mp (Finset.mem_filter.mp hu).1
            exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast huI.2)
    have hdisj_bl : Set.PairwiseDisjoint (Finset.Icc 1 (L - 1) : Set ℕ)
        (fun j => (Finset.Icc (j * Q_prev + 1) ((j + 1) * Q_prev)).filter (fun u => Nat.Coprime u Q_prev)) := by
      intro j₁ _ j₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]; intro u hu₁ hu₂
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hu₁).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hu₂).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (j₁ + 1) * Q_prev ≤ j₂ * Q_prev := Nat.mul_le_mul_right Q_prev hlt
        omega
      · have : (j₂ + 1) * Q_prev ≤ j₁ * Q_prev := Nat.mul_le_mul_right Q_prev hgt
        omega
    have hsub_bl : (Finset.Icc 1 (L - 1)).biUnion
        (fun j => (Finset.Icc (j * Q_prev + 1) ((j + 1) * Q_prev)).filter (fun u => Nat.Coprime u Q_prev)) ⊆
        U_set := by
      intro u hu
      obtain ⟨j, hj, hju⟩ := Finset.mem_biUnion.mp hu
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hju ⊢
      have hLQ : L * Q_prev ≤ R := Nat.div_mul_le_self R Q_prev
      have hjQ : (j + 1) * Q_prev ≤ L * Q_prev := Nat.mul_le_mul_right Q_prev (by omega)
      exact ⟨⟨by omega, hju.1.2.trans (hjQ.trans hLQ)⟩, hju.2⟩
    have hsum_bl : ∑ j ∈ Finset.Icc 1 (L - 1), (Nat.totient Q_prev : ℝ) / (((j + 1) * Q_prev : ℕ) : ℝ) ≤
        ∑ u ∈ U_set, (1 : ℝ) / (u : ℝ) := by
      calc ∑ j ∈ Finset.Icc 1 (L - 1), (Nat.totient Q_prev : ℝ) / (((j + 1) * Q_prev : ℕ) : ℝ)
          ≤ ∑ j ∈ Finset.Icc 1 (L - 1),
              ∑ u ∈ (Finset.Icc (j * Q_prev + 1) ((j + 1) * Q_prev)).filter (fun u => Nat.Coprime u Q_prev),
                (1 : ℝ) / (u : ℝ) := Finset.sum_le_sum hblock_ge
        _ = ∑ u ∈ (Finset.Icc 1 (L - 1)).biUnion
              (fun j => (Finset.Icc (j * Q_prev + 1) ((j + 1) * Q_prev)).filter (fun u => Nat.Coprime u Q_prev)),
              (1 : ℝ) / (u : ℝ) := (Finset.sum_biUnion hdisj_bl).symm
        _ ≤ ∑ u ∈ U_set, (1 : ℝ) / (u : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_bl fun _ _ _ => by positivity
    -- Harmonic sum lower bound: `log L - 1 ≤ ∑_{j = 1}^{L - 1} 1 / (j + 1)`!
    have hharm : Real.log (L : ℝ) - 1 ≤ ∑ j ∈ Finset.Icc 1 (L - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      have htele : ∀ m : ℕ, 2 ≤ m →
          Real.log ((m + 1 : ℕ) : ℝ) - 1 ≤ ∑ j ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ r ih =>
          by_cases hr1 : r = 1
          · subst hr1
            simp only [Nat.add_sub_cancel, Finset.Icc_self, Finset.sum_singleton, Nat.cast_add, Nat.cast_one]
            have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
            rw [Real.log_div (by norm_num) (by norm_num)] at h1
            have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            norm_num at h1 h2 ⊢; linarith
          · have hr2 : 2 ≤ r := by omega
            have hI : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [show r + 1 - 1 = r by omega, hI, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            have h1 := Real.log_le_sub_one_of_pos
              (div_pos (Nat.cast_pos.mpr (by omega : 0 < r + 2))
                (Nat.cast_pos.mpr (by omega : 0 < r + 1)))
            rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega))
              (Nat.cast_ne_zero.mpr (by omega))] at h1
            have h2 : ((r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) - 1 = 1 / ((r + 1 : ℕ) : ℝ) := by
              push_cast; field_simp; ring
            linarith [ih hr2]
      have hle := htele L hL_ge2
      have hlog_le : Real.log (L : ℝ) ≤ Real.log ((L + 1 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : L ≤ L + 1))
      linarith
    have hrew : ∑ j ∈ Finset.Icc 1 (L - 1), (Nat.totient Q_prev : ℝ) / (((j + 1) * Q_prev : ℕ) : ℝ) =
        (∏ p ∈ (Finset.Icc 1 T_prev).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))) *
          ∑ j ∈ Finset.Icc 1 (L - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have htot := totient_prod_primes ((Finset.Icc 1 T_prev).filter Nat.Prime)
        (fun p hp => (Finset.mem_filter.mp hp).2)
      change (Nat.totient Q_prev : ℝ) / (((j + 1) * Q_prev : ℕ) : ℝ) = _
      have hQp_ne : (Q_prev : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show (Nat.totient Q_prev : ℝ) =
        (Q_prev : ℝ) * ∏ p ∈ (Finset.Icc 1 T_prev).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) from htot]
      rw [Nat.cast_mul]; field_simp
    have hprod_nn : 0 ≤ ∏ p ∈ (Finset.Icc 1 T_prev).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    calc (∏ p ∈ (Finset.Icc 1 T_prev).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))) * (Real.log (L : ℝ) - 1)
        ≤ (∏ p ∈ (Finset.Icc 1 T_prev).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))) *
            ∑ j ∈ Finset.Icc 1 (L - 1), (1 : ℝ) / ((j + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hharm hprod_nn
      _ = ∑ j ∈ Finset.Icc 1 (L - 1), (Nat.totient Q_prev : ℝ) / (((j + 1) * Q_prev : ℕ) : ℝ) := hrew.symm
      _ ≤ ∑ u ∈ U_set, (1 : ℝ) / (u : ℝ) := hsum_bl
  -- Combine `∏_{p ∈ P_int} (1 - 1/p) * ∏_{p ≤ T_prev} (1 - 1/p) = ∏_{p ≤ T} (1 - 1/p) ≥ c_m / log T`!
  have hprod_merge :
      (∏ p ∈ P_int, (1 - (1 : ℝ) / (p : ℝ))) *
        (∏ p ∈ (Finset.Icc 1 T_prev).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))) =
      ∏ p ∈ (Finset.Icc 1 T).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) := by
    rw [mul_comm, ← Finset.prod_union]
    · congr 1; ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, P_int]
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, h2.trans (le_of_lt hT_gt)⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hle : p ≤ T_prev
        · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rw [Finset.disjoint_left]; intro p h1 h2
      have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
  -- Show `log L - 1 ≥ (1 / 16) * log T`!
  have hlogL_ge : (1 / 16 : ℝ) * Real.log (T : ℝ) ≤ Real.log (L : ℝ) - 1 := by
    -- We have `L = R / Q_prev`, `R ≥ (4 Q_prev)^2`, so `Q_prev ≤ R / (16 Q_prev)` and `L ≥ √R / 4`?
    -- Better: `L^4 ≥ (R / Q_prev)^4` and `4 Q_prev ≤ T^{1/4}` (`(4 Q_prev)^4 ≤ T`), while `R + 1 > √T`,
    -- so `R ≥ √T / 2`, hence `L ≥ R / Q_prev - 1 ≥ R / (2 Q_prev) ≥ (√T / 2) / (T^{1/4} / 2) = T^{1/4}`?
    -- Check exact Nat inequality: `(2 * L) ^ 4 ≥ T`!
    -- Wait: `(L + 1) * Q_prev > R`, and `L ≥ 16`, so `L + 1 ≤ 2 * L`, hence `2 * L * Q_prev > R`!
    -- And `R + 1 > √T` ⇒ `(R + 1)^2 > T`. Since `R ≥ 16`, `R + 1 ≤ 2 * R`, so `4 * R^2 > T`,
    -- Wait: `Q_prev ≤ R^{1/2} / 4`, so `L ≥ R / Q_prev - 1 ≥ R / (2 Q_prev) ≥ 2 R^{1/2}`!
    -- Wait: check `L^4 ≥ T` directly in `ℕ`!
    -- `Q_prev * L ≥ R - Q_prev`, and `Q_prev ≤ R / 16` (since `16 * Q_prev ≤ 16 * Q_prev^2 ≤ R`),
    -- so `Q_prev * L ≥ 15 * R / 16`! Actually `2 * Q_prev * L ≥ R`!
    -- Since `(4 * Q_prev)^2 ≤ R`, `Q_prev^2 ≤ R / 16`, so `Q_prev^4 ≤ R^2 / 256 ≤ T / 256`!
    -- And `R^2 ≥ (T / 4)` (since `R ≥ 2` and `(R + 1)^2 > T` ⇒ `4 * R^2 ≥ (R + 1)^2 > T`)!
    -- So `(2 * Q_prev * L)^4 ≥ R^4 ≥ T^2 / 16`, while `(2 * Q_prev)^4 = 16 * Q_prev^4 ≤ T / 16`!
    -- Therefore `(T / 16) * L^4 ≥ T^2 / 16`, which gives **`L^4 ≥ T`**!!
    have hR_ge2 : 2 ≤ R := by
      have h1 : 4 ≤ 4 * Q_prev := by omega
      have h2 : 4 * 4 ≤ (4 * Q_prev) * (4 * Q_prev) := Nat.mul_le_mul h1 h1
      have h3 : 16 ≤ (4 * Q_prev) ^ 2 := by simpa [sq] using h2
      omega
    have h4R2 : T < 4 * (R * R) := by
      have hlt : T < (R + 1) * (R + 1) := Nat.lt_succ_sqrt T
      have hle : R + 1 ≤ 2 * R := by omega
      have hmul : (R + 1) * (R + 1) ≤ (2 * R) * (2 * R) := Nat.mul_le_mul hle hle
      have heq : (2 * R) * (2 * R) = 4 * (R * R) := by ring
      omega
    have h2QL : R ≤ 2 * Q_prev * L := by
      have h1 : R < (L + 1) * Q_prev := by
        have := Nat.lt_mul_div_succ R (by omega : 0 < Q_prev)
        rw [mul_comm] at this; exact this
      have hL1 : L + 1 ≤ 2 * L := by omega
      have h2 : (L + 1) * Q_prev ≤ (2 * L) * Q_prev := Nat.mul_le_mul_right Q_prev hL1
      have h3 : (2 * L) * Q_prev = 2 * Q_prev * L := by ring
      omega
    have hQp4 : 256 * Q_prev ^ 4 ≤ T := by
      have h1 : (4 * Q_prev) ^ 4 = 256 * Q_prev ^ 4 := by ring
      have h2 : (4 * Q_prev) ^ 4 ≤ B₂ := by dsimp [B₂]; omega
      exact (h1 ▸ h2).trans hT_ge_B2
    have hL4_ge_T : T ≤ L ^ 4 := by
      have h1 : R ^ 4 ≤ (2 * Q_prev * L) ^ 4 := Nat.pow_le_pow_left h2QL 4
      have h2 : T ^ 2 ≤ 16 * R ^ 4 := by
        have : (4 * (R * R)) ^ 2 = 16 * R ^ 4 := by ring
        have hsq : T ^ 2 ≤ (4 * (R * R)) ^ 2 := Nat.pow_le_pow_left (le_of_lt h4R2) 2
        linarith
      have h3 : (2 * Q_prev * L) ^ 4 = 16 * Q_prev ^ 4 * L ^ 4 := by ring
      have h4 : T ^ 2 ≤ 256 * Q_prev ^ 4 * L ^ 4 := by linarith
      have h5 : T * T ≤ T * L ^ 4 := by
        calc T * T = T ^ 2 := by ring
          _ ≤ 256 * Q_prev ^ 4 * L ^ 4 := h4
          _ ≤ T * L ^ 4 := Nat.mul_le_mul_right (L ^ 4) hQp4
      exact Nat.le_of_mul_le_mul_left h5 (by omega)
    have hlog_L4 : Real.log (T : ℝ) ≤ 4 * Real.log (L : ℝ) := by
      have h1 : Real.log (T : ℝ) ≤ Real.log ((L : ℝ) ^ 4) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hL4_ge_T)
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlogT_ge : (16 : ℝ) / 3 ≤ Real.log (T : ℝ) := by
      -- `T ≥ 2^20`, and `log 2 > 1/2` (since `exp(1/2) < 2`, or `log(2^20) = 20 log 2 ≥ 10 > 16/3`)!
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 2) (by norm_num) (by norm_num)
          rw [abs_le] at hb
          simp [Finset.sum_range_succ, Nat.factorial] at hb
          norm_num at hb; linarith
        calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
          _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) h1
      have h1 : Real.log ((2 ^ 20 : ℕ) : ℝ) ≤ Real.log (T : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hT_ge_B3)
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_ofNat] at h1
      linarith
    linarith
  -- Final chain for `Good.card`:
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hP_int_nn : 0 ≤ ∏ p ∈ P_int, (1 - (1 : ℝ) / (p : ℝ)) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hGood_lb : c₀ * (D : ℝ) ≤ (Good.card : ℝ) := by
    have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    have h16logT_nn : 0 ≤ (1 / 16 : ℝ) * Real.log (T : ℝ) :=
      mul_nonneg (by norm_num) (le_of_lt hlogT_pos)
    calc c₀ * (D : ℝ)
        ≤ (c_m / 16) * (D : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hD_nn
      _ = (D : ℝ) * ((c_m / Real.log (T : ℝ)) * ((1 / 16 : ℝ) * Real.log (T : ℝ))) := by
          have hlogT_ne : Real.log (T : ℝ) ≠ 0 := ne_of_gt hlogT_pos
          field_simp
      _ ≤ (D : ℝ) * ((∏ p ∈ (Finset.Icc 1 T).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))) *
            (Real.log (L : ℝ) - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hD_nn
          exact mul_le_mul (hc_m T hT_ge2) hlogL_ge h16logT_nn
            (Finset.prod_nonneg fun p hp => by
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
              have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
              linarith)
      _ = (D : ℝ) * (∏ p ∈ P_int, (1 - (1 : ℝ) / (p : ℝ))) *
            ((∏ p ∈ (Finset.Icc 1 T_prev).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ))) *
              (Real.log (L : ℝ) - 1)) := by
          rw [← hprod_merge]; ring
      _ ≤ (D : ℝ) * (∏ p ∈ P_int, (1 - (1 : ℝ) / (p : ℝ))) * ∑ u ∈ U_set, (1 : ℝ) / (u : ℝ) := by
          refine mul_le_mul_of_nonneg_left hU_sum_ge (mul_nonneg hD_nn hP_int_nn)
      _ ≤ (Good.card : ℝ) := hGood_ge_sum
  exact ⟨T, D, Good, hT_gt, hD_pos, hD_pf, hGood_sub, hM_sqrt_le, hperiod, hGood_lb⟩

/-- Density zero of the Schinzel–Szekeres set `A(y)`: `|A(y)| / y → 0` as `y → ∞`.
Proved via `k` independent CRT scales from `single_scale_crt_density` + `smooth_tail_small`. -/
private lemma ssA_density_zero :
    ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℕ, ∀ y : ℕ, Y₀ ≤ y → ((ssA y).card : ℝ) ≤ ε * (y : ℝ) := by
  obtain ⟨c₀, hc₀_pos, hc₀_lt1, hscale⟩ := single_scale_crt_density
  intro ε hε
  -- Work with `η = min (ε / 4) (1 / 2)` so `η ∈ (0, 1/2]` and `4 η ≤ ε`!
  let η := min (ε / 4) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : 4 * η ≤ ε := by have := min_le_left (ε / 4) (1 / 2); linarith
  -- Choose `k ≥ 1` with `(1 - c₀)^k ≤ η`!
  have h1c_nn : 0 ≤ 1 - c₀ := by linarith
  have h1c_lt1 : 1 - c₀ < 1 := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hη_pos h1c_lt1
  let K := max k 1
  have hK_pos : 1 ≤ K := le_max_right _ _
  have hpow_le : (1 - c₀) ^ K ≤ η :=
    (pow_le_pow_of_le_one h1c_nn (le_of_lt h1c_lt1) (le_max_left k 1)).trans (le_of_lt hk)
  -- Build by induction on `j` a combined CRT modulus `D_j`, cutoff `T_j`, and bad set `Bad_j ⊆ Icc 1 D_j`
  -- such that:
  -- 1. `D_j.primeFactors ⊆ (Icc 1 T_j).filter Nat.Prime`,
  -- 2. `(Bad_j.card : ℝ) ≤ (1 - c₀)^j * (D_j : ℝ)`,
  -- 3. For every `y ≥ T_j`, `((ssA y).filter (fun n => η * y < n ∧ (n - 1) % D_j + 1 ∉ Bad_j)).card ≤ (j : ℝ) * (η / K) * y`.
  have hind : ∀ j : ℕ, ∃ (T D : ℕ) (Bad : Finset ℕ),
      1 ≤ T ∧ 1 ≤ D ∧
      D.primeFactors ⊆ (Finset.Icc 1 T).filter Nat.Prime ∧
      Bad ⊆ Finset.Icc 1 D ∧
      (Bad.card : ℝ) ≤ (1 - c₀) ^ j * (D : ℝ) ∧
      ∀ y : ℕ, T < y →
        (((ssA y).filter (fun n : ℕ => η * (y : ℝ) < (n : ℝ) ∧ (n - 1) % D + 1 ∉ Bad)).card : ℝ) ≤
          (j : ℝ) * (η / (K : ℝ)) * (y : ℝ) := by
    intro j
    induction j with
    | zero =>
      refine ⟨1, 1, {1}, le_refl 1, le_refl 1, by simp, by simp, by simp, fun y _ => ?_⟩
      have hemp : (ssA y).filter (fun n : ℕ => η * (y : ℝ) < (n : ℝ) ∧ (n - 1) % 1 + 1 ∉ ({1} : Finset ℕ)) = ∅ := by
        ext n; simp [Nat.mod_one]
      rw [hemp]; simp
    | succ j ih =>
      obtain ⟨T_p, D_p, Bad_p, hTp1, hDp1, hDp_pf, hBadp_sub, hBadp_card, hBadp_exc⟩ := ih
      -- Choose `M_p` so `T_p`-smooth tail `> M_p` has reciprocal sum `≤ η / K`!
      have hδ_pos : 0 < η / (K : ℝ) := div_pos hη_pos (Nat.cast_pos.mpr (by omega))
      obtain ⟨M_p, hMp1, htail⟩ := smooth_tail_small ((Finset.Icc 1 T_p).filter Nat.Prime)
        (fun p hp => (Finset.mem_filter.mp hp).2) hδ_pos
      -- Apply `single_scale_crt_density` at `(T_p, M_p, η)`!
      obtain ⟨T_n, D_n, Good_n, hTn_gt, hDn1, hDn_pf, hGood_sub, hM_sqrt, hper_n, hGood_lb⟩ :=
        hscale T_p M_p η hTp1 hMp1 hη_pos
      let Bad_n := (Finset.Icc 1 D_n) \ Good_n
      have hBadn_sub : Bad_n ⊆ Finset.Icc 1 D_n := Finset.sdiff_subset
      have hBadn_card : (Bad_n.card : ℝ) ≤ (1 - c₀) * (D_n : ℝ) := by
        have h1 : Bad_n.card + Good_n.card = D_n := by
          rw [Finset.card_sdiff_add_card_eq_card hGood_sub]; simp
        have h2 : (Bad_n.card : ℝ) + (Good_n.card : ℝ) = (D_n : ℝ) := by exact_mod_cast h1
        linarith
      -- Coprimality of `D_p` and `D_n`!
      have hcop : Nat.Coprime D_p D_n := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne1
        have hp1 : p ∈ D_p.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, hdvd.trans (Nat.gcd_dvd_left _ _), by omega⟩
        have hp2 : p ∈ D_n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp, hdvd.trans (Nat.gcd_dvd_right _ _), by omega⟩
        have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hDp_pf hp1)).1).2
        have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hDn_pf hp2)).1).1
        omega
      let D_new := D_p * D_n
      have hDnew1 : 1 ≤ D_new := Nat.mul_pos hDp1 hDn1
      have hDnew_pf : D_new.primeFactors ⊆ (Finset.Icc 1 T_n).filter Nat.Prime := by
        intro p hp
        rw [Nat.primeFactors_mul (by omega) (by omega), Finset.mem_union] at hp
        rcases hp with hp1 | hp2
        · have h := Finset.mem_filter.mp (hDp_pf hp1)
          have hI := Finset.mem_Icc.mp h.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1, hI.2.trans (le_of_lt hTn_gt)⟩, h.2⟩
        · have h := Finset.mem_filter.mp (hDn_pf hp2)
          have hI := Finset.mem_Ioc.mp h.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hI.2⟩, h.2⟩
      let Bad_new := (Finset.Icc 1 D_new).filter
        (fun r => (r - 1) % D_p + 1 ∈ Bad_p ∧ (r - 1) % D_n + 1 ∈ Bad_n)
      have hBadnew_sub : Bad_new ⊆ Finset.Icc 1 D_new := Finset.filter_subset _ _
      have hBadnew_card : (Bad_new.card : ℝ) ≤ (1 - c₀) ^ (j + 1) * (D_new : ℝ) := by
        have hcrt := crt_card_mul hDp1 hDn1 hcop Bad_p hBadp_sub Bad_n hBadn_sub
        have hcast : (Bad_new.card : ℝ) = (Bad_p.card : ℝ) * (Bad_n.card : ℝ) := by exact_mod_cast hcrt
        rw [hcast, pow_succ, Nat.cast_mul]
        calc (Bad_p.card : ℝ) * (Bad_n.card : ℝ)
            ≤ ((1 - c₀) ^ j * (D_p : ℝ)) * ((1 - c₀) * (D_n : ℝ)) :=
              mul_le_mul hBadp_card hBadn_card (by positivity) (by positivity)
          _ = (1 - c₀) ^ j * (1 - c₀) * ((D_p : ℝ) * (D_n : ℝ)) := by ring
      refine ⟨T_n, D_new, Bad_new, by omega, hDnew1, hDnew_pf, hBadnew_sub, hBadnew_card, fun y hy => ?_⟩
      -- If `n ∈ ssA y`, `η * y < n`, and `(n - 1) % D_new + 1 ∉ Bad_new`:
      -- either `(n - 1) % D_p + 1 ∉ Bad_p` (bounded by IH!),
      -- or `(n - 1) % D_n + 1 ∈ Good_n`!
      -- In the second case, `partOn (Ioc T_p T_n) n ≤ √T_n`, so `partOn (Icc 1 T_p) n` MUST be `> M_p`
      -- (otherwise `partOn (Icc 1 T_n) n ≤ M_p * √T_n ≤ η * T_n`, making `b > y / T_n`, so `ssFun n > y`!)!
      let P_p := (Finset.Icc 1 T_p).filter Nat.Prime
      let P_int := (Finset.Ioc T_p T_n).filter Nat.Prime
      let P_n := (Finset.Icc 1 T_n).filter Nat.Prime
      have hE_sub : (ssA y).filter (fun n : ℕ => η * (y : ℝ) < (n : ℝ) ∧ (n - 1) % D_new + 1 ∉ Bad_new) ⊆
          (ssA y).filter (fun n : ℕ => η * (y : ℝ) < (n : ℝ) ∧ (n - 1) % D_p + 1 ∉ Bad_p) ∪
          (Finset.Icc 1 y).filter (fun n : ℕ => M_p < partOn P_p n) := by
        intro n hn
        rw [Finset.mem_filter] at hn
        have hnA := hn.1
        have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hnA).1
        have hnF : ssFun n ≤ y := (Finset.mem_filter.mp hnA).2
        have hn_gt := hn.2.1
        have hn_notBad := hn.2.2
        rw [Finset.mem_union]
        by_cases hp_in : (n - 1) % D_p + 1 ∈ Bad_p
        · right
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_Icc.mpr hnI, ?_⟩
          -- Show `(n - 1) % D_n + 1 ∈ Good_n`!
          have hmod_p : ((n - 1) % D_new + 1 - 1) % D_p + 1 = (n - 1) % D_p + 1 := by
            rw [Nat.add_sub_cancel, Nat.mod_mul_right_mod]
          have hmod_n : ((n - 1) % D_new + 1 - 1) % D_n + 1 = (n - 1) % D_n + 1 := by
            rw [Nat.add_sub_cancel, Nat.mod_mul_left_mod]
          have hn_notBadn : (n - 1) % D_n + 1 ∉ Bad_n := by
            intro hbn
            apply hn_notBad
            rw [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, by have := Nat.mod_lt (n - 1) (by omega : 0 < D_new); omega⟩, ?_, ?_⟩
            · rwa [hmod_p]
            · rwa [hmod_n]
          have hn_Goodn : (n - 1) % D_n + 1 ∈ Good_n := by
            have hinI : (n - 1) % D_n + 1 ∈ Finset.Icc 1 D_n :=
              Finset.mem_Icc.mpr ⟨by omega, by have := Nat.mod_lt (n - 1) (by omega : 0 < D_n); omega⟩
            by_contra hng
            exact hn_notBadn (Finset.mem_sdiff.mpr ⟨hinI, hng⟩)
          have hc_le : partOn P_int n ≤ Nat.sqrt T_n := hper_n n hnI.1 hn_Goodn
          -- Suppose `partOn P_p n ≤ M_p`; derive contradiction to `ssFun n ≤ y`!
          by_contra ha_le; push Not at ha_le
          have hPn_eq : P_n = P_p ∪ P_int := by
            ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, P_n, P_p, P_int]
            constructor
            · rintro ⟨⟨h1, h2⟩, hp⟩
              by_cases hle : p ≤ T_p
              · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
              · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
            · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
              · exact ⟨⟨h1, h2.trans (le_of_lt hTn_gt)⟩, hp⟩
              · exact ⟨⟨by omega, h2⟩, hp⟩
          have hdj : Disjoint P_p P_int := by
            rw [Finset.disjoint_left]; intro p h1 h2
            have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
            have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
            omega
          have han_le : ((partOn P_n n : ℕ) : ℝ) ≤ η * (T_n : ℝ) := by
            have h1 : partOn P_n n = partOn P_p n * partOn P_int n := by
              rw [hPn_eq, partOn_union_disjoint hdj]
            have h2 : partOn P_n n ≤ M_p * Nat.sqrt T_n := by
              rw [h1]; exact Nat.mul_le_mul ha_le hc_le
            exact (by exact_mod_cast h2 : ((partOn P_n n : ℕ) : ℝ) ≤ ((M_p * Nat.sqrt T_n : ℕ) : ℝ)).trans hM_sqrt
          obtain ⟨ha_dvd, hb_rough⟩ := smooth_rough_factor (T := T_n) hnI.1
          let a := partOn P_n n
          let b := n / a
          have hab_mul : b * a = n := Nat.div_mul_cancel ha_dvd
          have ha_pos : 0 < a := partOn_pos (fun p hp => (Finset.mem_filter.mp hp).2) n
          have hb_gt : (y : ℝ) / (T_n : ℝ) < (b : ℝ) := by
            have hcast : (b : ℝ) * (a : ℝ) = (n : ℝ) := by exact_mod_cast hab_mul
            have h1 : η * (y : ℝ) < (b : ℝ) * (η * (T_n : ℝ)) := by
              calc η * (y : ℝ) < (n : ℝ) := hn_gt
                _ = (b : ℝ) * (a : ℝ) := hcast.symm
                _ ≤ (b : ℝ) * (η * (T_n : ℝ)) := mul_le_mul_of_nonneg_left han_le (by positivity)
            have h2 : (y : ℝ) < (b : ℝ) * (T_n : ℝ) := by nlinarith
            exact (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mpr h2
          have hb2 : 2 ≤ b := by
            have h1 : (1 : ℝ) < (y : ℝ) / (T_n : ℝ) :=
              (one_lt_div (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hy)
            have h2 : (1 : ℝ) < (b : ℝ) := h1.trans hb_gt
            have h3 : 1 < b := by exact_mod_cast h2
            omega
          have hb_mf_gt : T_n < b.minFac :=
            hb_rough b.minFac (Nat.mem_primeFactors.mpr
              ⟨Nat.minFac_prime (show b ≠ 1 by omega), Nat.minFac_dvd b, show b ≠ 0 by omega⟩)
          have hFn_gt : y < ssFun n := by
            have h1 : y < b * T_n := by
              have h2 : (y : ℝ) < (b : ℝ) * (T_n : ℝ) :=
                (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mp hb_gt
              exact_mod_cast h2
            have h2 : b * T_n < b * b.minFac := Nat.mul_lt_mul_of_pos_left hb_mf_gt (by omega)
            have hb_dvd : b ∣ n := ⟨a, by linarith⟩
            have h3 : b * b.minFac ≤ ssFun n := ssFun_ge_of_dvd (by omega) hb_dvd hb2
            omega
          omega
        · left
          exact Finset.mem_filter.mpr ⟨hnA, hn_gt, hp_in⟩
      -- Bound `|{n ∈ Icc 1 y : M_p < partOn P_p n}| ≤ (η / K) * y` via `htail`!
      have htail_cnt : (((Finset.Icc 1 y).filter (fun n => M_p < partOn P_p n)).card : ℝ) ≤
          (η / (K : ℝ)) * (y : ℝ) := by
        let S_tail := (Finset.Ioc M_p y).filter (fun a => a.primeFactors ⊆ P_p)
        have hsub_t : (Finset.Icc 1 y).filter (fun n => M_p < partOn P_p n) ⊆
            S_tail.biUnion (fun a => (Finset.Icc 1 y).filter (fun n => a ∣ n)) := by
          intro n hn
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          refine Finset.mem_biUnion.mpr ⟨partOn P_p n, ?_, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, partOn_dvd (by omega)⟩⟩
          rw [Finset.mem_filter, Finset.mem_Ioc]
          have hle_n : partOn P_p n ≤ n := Nat.le_of_dvd (by omega) (partOn_dvd (by omega))
          exact ⟨⟨hn.2, hle_n.trans hn.1.2⟩, partOn_primeFactors_subset (fun p hp => (Finset.mem_filter.mp hp).2) n⟩
        have hmult_le : ∀ a ∈ S_tail,
            (((Finset.Icc 1 y).filter (fun n => a ∣ n)).card : ℝ) ≤ (y : ℝ) * ((1 : ℝ) / (a : ℝ)) := by
          intro a ha
          have ha_pos : 1 ≤ a := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1; omega
          have hcard : ((Finset.Icc 1 y).filter (fun n => a ∣ n)).card = y / a := card_Icc_dvd ha_pos
          rw [hcard, mul_one_div]
          exact Nat.cast_div_le
        have h1 : (((Finset.Icc 1 y).filter (fun n => M_p < partOn P_p n)).card : ℝ) ≤
            ∑ a ∈ S_tail, (((Finset.Icc 1 y).filter (fun n => a ∣ n)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_t).trans Finset.card_biUnion_le
        calc (((Finset.Icc 1 y).filter (fun n => M_p < partOn P_p n)).card : ℝ)
            ≤ ∑ a ∈ S_tail, ((y : ℝ) * ((1 : ℝ) / (a : ℝ))) := h1.trans (Finset.sum_le_sum hmult_le)
          _ = (y : ℝ) * ∑ a ∈ S_tail, (1 : ℝ) / (a : ℝ) := by rw [← Finset.mul_sum]
          _ ≤ (y : ℝ) * (η / (K : ℝ)) := mul_le_mul_of_nonneg_left (htail y) (by positivity)
          _ = (η / (K : ℝ)) * (y : ℝ) := by ring
      have hcard_u : (((ssA y).filter (fun n : ℕ => η * (y : ℝ) < (n : ℝ) ∧ (n - 1) % D_new + 1 ∉ Bad_new)).card : ℝ) ≤
          (((ssA y).filter (fun n : ℕ => η * (y : ℝ) < (n : ℝ) ∧ (n - 1) % D_p + 1 ∉ Bad_p)).card : ℝ) +
          (((Finset.Icc 1 y).filter (fun n : ℕ => M_p < partOn P_p n)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hE_sub).trans (Finset.card_union_le _ _)
      have hIH_y := hBadp_exc y (hTn_gt.trans hy)
      push_cast; linarith
  -- Apply `hind K`!
  obtain ⟨T_K, D_K, Bad_K, hTK1, hDK1, _, hBadK_sub, hBadK_card, hBadK_exc⟩ := hind K
  let Y₀ := max (T_K + 1) (Nat.ceil ((D_K : ℝ) / η) + 1)
  refine ⟨Y₀, fun y hy => ?_⟩
  have hyT : T_K < y := by have : T_K + 1 ≤ y := (le_max_left _ _).trans hy; omega
  have hDK_le : (D_K : ℝ) ≤ η * (y : ℝ) := by
    have h1 : (D_K : ℝ) / η ≤ (y : ℝ) := by
      have h2 := Nat.le_ceil ((D_K : ℝ) / η)
      have h3 : (Nat.ceil ((D_K : ℝ) / η) : ℝ) ≤ (y : ℝ) := by
        exact_mod_cast (show Nat.ceil ((D_K : ℝ) / η) ≤ y by
          have : Nat.ceil ((D_K : ℝ) / η) + 1 ≤ y := (le_max_right _ _).trans hy; omega)
      linarith
    have := (div_le_iff₀ hη_pos).mp h1; linarith
  -- Partition `ssA y` into:
  -- (1) `n ≤ η * y` (≤ `η * y`),
  -- (2) `n > η * y` and `(n - 1) % D_K + 1 ∈ Bad_K` (≤ `(y / D_K + 1) * Bad_K.card ≤ η * y + D_K ≤ 2 η y`),
  -- (3) `n > η * y` and `(n - 1) % D_K + 1 ∉ Bad_K` (≤ `K * (η / K) * y = η * y`)!
  have hsub_all : ssA y ⊆
      (Finset.Icc 1 (Nat.floor (η * (y : ℝ)))) ∪
      ((Finset.Icc 1 y).filter (fun n : ℕ => (n - 1) % D_K + 1 ∈ Bad_K)) ∪
      ((ssA y).filter (fun n : ℕ => η * (y : ℝ) < (n : ℝ) ∧ (n - 1) % D_K + 1 ∉ Bad_K)) := by
    intro n hn
    have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hle : (n : ℝ) ≤ η * (y : ℝ)
    · left; left
      exact Finset.mem_Icc.mpr ⟨hnI.1, Nat.le_floor hle⟩
    · push Not at hle
      by_cases hb : (n - 1) % D_K + 1 ∈ Bad_K
      · left; right
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hnI, hb⟩
      · right
        exact Finset.mem_filter.mpr ⟨hn, hle, hb⟩
  have hc1 : ((Finset.Icc 1 (Nat.floor (η * (y : ℝ)))).card : ℝ) ≤ η * (y : ℝ) := by
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have hc2 : (((Finset.Icc 1 y).filter (fun n : ℕ => (n - 1) % D_K + 1 ∈ Bad_K)).card : ℝ) ≤
      2 * η * (y : ℝ) := by
    have hper := count_periodic_le hDK1 Bad_K hBadK_sub y
    have hperR : (((Finset.Icc 1 y).filter (fun n : ℕ => (n - 1) % D_K + 1 ∈ Bad_K)).card : ℝ) ≤
        (((y / D_K : ℕ) : ℝ) + 1) * (Bad_K.card : ℝ) := by exact_mod_cast hper
    have hdiv : ((y / D_K : ℕ) : ℝ) ≤ (y : ℝ) / (D_K : ℝ) := Nat.cast_div_le
    have hBad_le_eta : (Bad_K.card : ℝ) ≤ η * (D_K : ℝ) :=
      hBadK_card.trans (mul_le_mul_of_nonneg_right hpow_le (by positivity))
    have hBad_le_D : (Bad_K.card : ℝ) ≤ (D_K : ℝ) := by
      have : Bad_K.card ≤ D_K := by
        simpa using Finset.card_le_card hBadK_sub
      exact_mod_cast this
    have hDK_ne : (D_K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm1 : ((y / D_K : ℕ) : ℝ) * (Bad_K.card : ℝ) ≤ η * (y : ℝ) := by
      calc ((y / D_K : ℕ) : ℝ) * (Bad_K.card : ℝ)
          ≤ ((y : ℝ) / (D_K : ℝ)) * (η * (D_K : ℝ)) :=
            mul_le_mul hdiv hBad_le_eta (by positivity) (by positivity)
        _ = η * (y : ℝ) := by field_simp
    linarith
  have hc3 : (((ssA y).filter (fun n : ℕ => η * (y : ℝ) < (n : ℝ) ∧ (n - 1) % D_K + 1 ∉ Bad_K)).card : ℝ) ≤
      η * (y : ℝ) := by
    have h := hBadK_exc y hyT
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : (K : ℝ) * (η / (K : ℝ)) * (y : ℝ) = η * (y : ℝ) := by field_simp
    linarith
  have htot : ((ssA y).card : ℝ) ≤
      ((Finset.Icc 1 (Nat.floor (η * (y : ℝ)))).card : ℝ) +
      (((Finset.Icc 1 y).filter (fun n : ℕ => (n - 1) % D_K + 1 ∈ Bad_K)).card : ℝ) +
      (((ssA y).filter (fun n : ℕ => η * (y : ℝ) < (n : ℝ) ∧ (n - 1) % D_K + 1 ∉ Bad_K)).card : ℝ) := by
    have h1 := (Finset.card_le_card hsub_all).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le
      (Finset.Icc 1 (Nat.floor (η * (y : ℝ))))
      ((Finset.Icc 1 y).filter (fun n : ℕ => (n - 1) % D_K + 1 ∈ Bad_K))
    exact_mod_cast (by omega : (ssA y).card ≤ _)
  have hy_nn : (0 : ℝ) ≤ (y : ℝ) := by positivity
  nlinarith

/-- Reciprocal sum upper bound for the Schinzel–Szekeres extremal set `B(y)`:
`∑_{n ∈ B(y)} 1/n ≤ 1 + o(1)` as `y → ∞`. -/
private lemma ssB_recipSum_le :
    ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℕ, ∀ y : ℕ, Y₀ ≤ y → recipSum (ssB y) ≤ 1 + ε := by
  intro ε hε
  -- Pick `U ≥ 2` with `1 / log U ≤ ε / 4`!
  let U : ℕ := Nat.ceil (Real.exp (4 / ε)) + 2
  have hU2 : 2 ≤ U := by omega
  have hlogU_ge : 4 / ε ≤ Real.log (U : ℝ) := by
    have h1 : Real.exp (4 / ε) ≤ (U : ℝ) := by
      have := Nat.le_ceil (Real.exp (4 / ε))
      have : (Nat.ceil (Real.exp (4 / ε)) : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ U)
      linarith
    calc 4 / ε = Real.log (Real.exp (4 / ε)) := (Real.log_exp _).symm
      _ ≤ Real.log (U : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hinv_logU : 1 / Real.log (U : ℝ) ≤ ε / 4 := by
    have hlogU_pos : 0 < Real.log (U : ℝ) := lt_of_lt_of_le (by positivity) hlogU_ge
    rw [div_le_div_iff₀ hlogU_pos (by norm_num)]
    have := (div_le_iff₀ hε).mp hlogU_ge
    linarith
  let Q_U := ∏ p ∈ (Finset.Icc 1 U).filter Nat.Prime, p
  have hQU_pos : 1 ≤ Q_U :=
    Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos)
  obtain ⟨Y₁, hY₁⟩ := ssA_density_zero (ε / (4 * (U : ℝ))) (by positivity)
  let Y₀ := max (max Y₁ 2) (Nat.ceil (4 * (Q_U : ℝ) / ε) + 1)
  refine ⟨Y₀, fun y hy => ?_⟩
  have hy1 : 1 ≤ y := by have : 2 ≤ y := (le_max_right _ _).trans ((le_max_left _ _).trans hy); omega
  have hyY₁ : Y₁ ≤ y := (le_max_left _ _).trans ((le_max_left _ _).trans hy)
  -- Step 1: Pairwise disjoint multiples of `ssB y` inside `Icc 1 y` give `∑_{n ∈ B(y)} ⌊y/n⌋ ≤ y`!
  have hsum_fl : ∑ n ∈ ssB y, (y / n) ≤ y := by
    have hpw : Set.PairwiseDisjoint (ssB y : Set ℕ)
        (fun n => (Finset.Icc 1 y).filter (fun k => n ∣ k)) := by
      intro m hm n hn hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]; intro k hkm hkn
      rw [Finset.mem_filter, Finset.mem_Icc] at hkm hkn
      have hlcm : Nat.lcm m n ∣ k := Nat.lcm_dvd hkm.2 hkn.2
      have hgt := ssB_lcm_gt hy1 hm hn hne
      have hle := Nat.le_of_dvd (by omega) hlcm
      omega
    have hcard_n : ∀ n ∈ ssB y, ((Finset.Icc 1 y).filter (fun k => n ∣ k)).card = y / n := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      exact card_Icc_dvd (by omega)
    calc ∑ n ∈ ssB y, (y / n)
        = ∑ n ∈ ssB y, ((Finset.Icc 1 y).filter (fun k => n ∣ k)).card :=
          Finset.sum_congr rfl fun n hn => (hcard_n n hn).symm
      _ = ((ssB y).biUnion (fun n => (Finset.Icc 1 y).filter (fun k => n ∣ k))).card :=
          (Finset.card_biUnion hpw).symm
      _ ≤ (Finset.Icc 1 y).card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
      _ = y := by simp
  have hrec_le : (y : ℝ) * recipSum (ssB y) ≤ (y : ℝ) + ((ssB y).card : ℝ) := by
    have hfl_ge : ∀ n ∈ ssB y, (y : ℝ) / (n : ℝ) - 1 ≤ ((y / n : ℕ) : ℝ) := by
      intro n hn
      have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
      have h1 : y < (y / n + 1) * n := by
        have := Nat.lt_mul_div_succ y hn_pos; rw [mul_comm] at this; exact this
      have h2 : (y : ℝ) < (((y / n : ℕ) : ℝ) + 1) * (n : ℝ) := by exact_mod_cast h1
      have h3 : (y : ℝ) / (n : ℝ) < ((y / n : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr h2
      linarith
    have hsum1 : ∑ n ∈ ssB y, ((y : ℝ) / (n : ℝ) - 1) ≤ (y : ℝ) := by
      calc ∑ n ∈ ssB y, ((y : ℝ) / (n : ℝ) - 1)
          ≤ ∑ n ∈ ssB y, ((y / n : ℕ) : ℝ) := Finset.sum_le_sum hfl_ge
        _ ≤ (y : ℝ) := by exact_mod_cast hsum_fl
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum1
    have hsum2 : ∑ n ∈ ssB y, (y : ℝ) / (n : ℝ) = (y : ℝ) * recipSum (ssB y) := by
      dsimp [recipSum]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    linarith
  -- Step 2: Bound `(ssB y).card ≤ ε * y`!
  -- Split `ssB y` into `n.minFac ≤ U` (maps injectively into `Icc 2 U × ssA y`, so `≤ U * |ssA y| ≤ ε/4 * y`)
  -- and `U < n.minFac` (coprime to `Q_U`, so `≤ (y / Q_U + 1) * φ(Q_U) ≤ (1/log U) * y + Q_U ≤ ε/2 * y`)!
  have hB_split : (ssB y).card ≤
      ((ssB y).filter (fun n => n.minFac ≤ U)).card +
      ((Finset.Icc 1 y).filter (fun n => Nat.Coprime n Q_U)).card := by
    have hsub : ssB y ⊆
        (ssB y).filter (fun n => n.minFac ≤ U) ∪
        (Finset.Icc 1 y).filter (fun n => Nat.Coprime n Q_U) := by
      intro n hn
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      rw [Finset.mem_union]
      by_cases hmf : n.minFac ≤ U
      · exact Or.inl (Finset.mem_filter.mpr ⟨hn, hmf⟩)
      · right
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnI.2⟩, ?_⟩
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hpP := (Finset.mem_filter.mp hp).2
        have hpU := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        rw [Nat.coprime_comm]
        refine hpP.coprime_iff_not_dvd.mpr fun hpd => ?_
        have := Nat.minFac_le_of_dvd hpP.two_le hpd
        omega
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc_small : (((ssB y).filter (fun n => n.minFac ≤ U)).card : ℝ) ≤ (ε / 4) * (y : ℝ) := by
    have hcard_le : ((ssB y).filter (fun n => n.minFac ≤ U)).card ≤ U * (ssA y).card := by
      have hinj : ((ssB y).filter (fun n => n.minFac ≤ U)).card ≤
          ((Finset.Icc 1 U) ×ˢ ssA y).card := by
        refine Finset.card_le_card_of_injOn (fun n => (n.minFac, n / n.minFac)) ?_ ?_
        · intro n hn
          rw [Finset.mem_coe, Finset.mem_filter] at hn
          have hnB := hn.1
          have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hnB).1
          have hmfP : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
          have hdiv_lt : n / n.minFac < n := Nat.div_lt_self (by omega) hmfP.one_lt
          have hdiv_dvd : n / n.minFac ∣ n := ⟨n.minFac, (Nat.div_mul_cancel (Nat.minFac_dvd n)).symm⟩
          have hdiv_pos : 1 ≤ n / n.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hmfP.pos
          have hF : ssFun (n / n.minFac) ≤ y :=
            (Finset.mem_filter.mp hnB).2.2 (n / n.minFac)
              (Nat.mem_divisors.mpr ⟨hdiv_dvd, by omega⟩) hdiv_lt
          exact Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hmfP.one_le, hn.2⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdiv_pos, hdiv_lt.le.trans hnI.2⟩, hF⟩⟩)
        · intro a ha b hb heq
          rw [Finset.mem_coe, Finset.mem_filter] at ha hb
          have h1 : a.minFac = b.minFac := congrArg Prod.fst heq
          have h2 : a / a.minFac = b / b.minFac := congrArg Prod.snd heq
          calc a = (a / a.minFac) * a.minFac := (Nat.div_mul_cancel (Nat.minFac_dvd a)).symm
            _ = (b / b.minFac) * b.minFac := by rw [h2, h1]
            _ = b := Nat.div_mul_cancel (Nat.minFac_dvd b)
      rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at hinj
      exact hinj
    have hA_le := hY₁ y hyY₁
    have hU_ne : (U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (((ssB y).filter (fun n => n.minFac ≤ U)).card : ℝ)
        ≤ (U : ℝ) * ((ssA y).card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ (U : ℝ) * ((ε / (4 * (U : ℝ))) * (y : ℝ)) := mul_le_mul_of_nonneg_left hA_le (by positivity)
      _ = (ε / 4) * (y : ℝ) := by field_simp
  have hc_large : (((Finset.Icc 1 y).filter (fun n => Nat.Coprime n Q_U)).card : ℝ) ≤
      (ε / 2) * (y : ℝ) := by
    have hsub : (Finset.Icc 1 y).filter (fun n => Nat.Coprime n Q_U) ⊆
        (Finset.Icc 1 ((y / Q_U + 1) * Q_U)).filter (fun n => Nat.Coprime n Q_U) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have := Nat.lt_mul_div_succ y (by omega : 0 < Q_U); rw [mul_comm] at this
      exact ⟨⟨hn.1.1, by omega⟩, hn.2⟩
    have hcard : ((Finset.Icc 1 y).filter (fun n => Nat.Coprime n Q_U)).card ≤
        (y / Q_U + 1) * Nat.totient Q_U := by
      calc ((Finset.Icc 1 y).filter (fun n => Nat.Coprime n Q_U)).card
          ≤ ((Finset.Icc 1 ((y / Q_U + 1) * Q_U)).filter (fun n => Nat.Coprime n Q_U)).card :=
            Finset.card_le_card hsub
        _ = (y / Q_U + 1) * Nat.totient Q_U := count_coprime_Icc_mul hQU_pos _
    have hcast : (((Finset.Icc 1 y).filter (fun n => Nat.Coprime n Q_U)).card : ℝ) ≤
        (((y / Q_U : ℕ) : ℝ) + 1) * (Nat.totient Q_U : ℝ) := by exact_mod_cast hcard
    have htot := totient_prod_primes ((Finset.Icc 1 U).filter Nat.Prime)
      (fun p hp => (Finset.mem_filter.mp hp).2)
    have heuler := prod_one_sub_inv_prime_le U hU2
    have htot_le_Q : (Nat.totient Q_U : ℝ) ≤ (Q_U : ℝ) := by exact_mod_cast Nat.totient_le Q_U
    have hdiv : ((y / Q_U : ℕ) : ℝ) ≤ (y : ℝ) / (Q_U : ℝ) := Nat.cast_div_le
    have hQU_ne : (Q_U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm1 : ((y / Q_U : ℕ) : ℝ) * (Nat.totient Q_U : ℝ) ≤ (ε / 4) * (y : ℝ) := by
      have htot_nn : (0 : ℝ) ≤ (Nat.totient Q_U : ℝ) := Nat.cast_nonneg _
      have htot_le : (Nat.totient Q_U : ℝ) ≤ (Q_U : ℝ) * (1 / Real.log (U : ℝ)) := by
        rw [show (Nat.totient Q_U : ℝ) = (Q_U : ℝ) * ∏ p ∈ (Finset.Icc 1 U).filter Nat.Prime, (1 - (1 : ℝ) / (p : ℝ)) from htot]
        exact mul_le_mul_of_nonneg_left heuler (by positivity)
      calc ((y / Q_U : ℕ) : ℝ) * (Nat.totient Q_U : ℝ)
          ≤ ((y : ℝ) / (Q_U : ℝ)) * ((Q_U : ℝ) * (1 / Real.log (U : ℝ))) :=
            mul_le_mul hdiv htot_le htot_nn (by positivity)
        _ = (y : ℝ) * (1 / Real.log (U : ℝ)) := by field_simp
        _ ≤ (y : ℝ) * (ε / 4) := mul_le_mul_of_nonneg_left hinv_logU (by positivity)
        _ = (ε / 4) * (y : ℝ) := by ring
    have hQU_le : (Q_U : ℝ) ≤ (ε / 4) * (y : ℝ) := by
      have h1 : 4 * (Q_U : ℝ) / ε ≤ (y : ℝ) := by
        have h2 := Nat.le_ceil (4 * (Q_U : ℝ) / ε)
        have h3 : (Nat.ceil (4 * (Q_U : ℝ) / ε) : ℝ) ≤ (y : ℝ) := by
          exact_mod_cast (show Nat.ceil (4 * (Q_U : ℝ) / ε) ≤ y by
            have : Nat.ceil (4 * (Q_U : ℝ) / ε) + 1 ≤ y := (le_max_right _ _).trans hy; omega)
        linarith
      have := (div_le_iff₀ hε).mp h1
      linarith
    linarith
  have hB_le : ((ssB y).card : ℝ) ≤ ε * (y : ℝ) := by
    have h1 : ((ssB y).card : ℝ) ≤
        (((ssB y).filter (fun n => n.minFac ≤ U)).card : ℝ) +
        (((Finset.Icc 1 y).filter (fun n => Nat.Coprime n Q_U)).card : ℝ) := by exact_mod_cast hB_split
    linarith
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul : (y : ℝ) * recipSum (ssB y) ≤ (y : ℝ) * (1 + ε) := by linarith
  exact le_of_mul_le_mul_left hmul hy_pos

/-! ### Part 3: Complete Three-Regime Resolution of Erdős Problem #784 (Ruzsa 1982) -/

/-- Regime 1 (`0 ≤ C < 1`): Elementary union bound `H_C(N) ≥ (1 - C) N`. -/
theorem smallSieve_lt_one {C : ℝ} (hC0 : 0 ≤ C) (N : ℕ) :
    (1 - C) * (N : ℝ) ≤ (smallSieveMin N C : ℝ) := by
  have hmem := Nat.sInf_mem (smallSieveMin_set_nonempty N hC0)
  obtain ⟨A, hA, hsum, hcard⟩ := hmem
  dsimp [smallSieveMin]
  rw [← hcard]
  have hcover : (Finset.Icc 1 N).card ≤
      unsievedCount N A + ∑ a ∈ A, ((Finset.Icc 1 N).filter (fun m => a ∣ m)).card := by
    have hsub : Finset.Icc 1 N ⊆
        (Finset.Icc 1 N).filter (fun m => ∀ a ∈ A, ¬ a ∣ m) ∪
        A.biUnion (fun a => (Finset.Icc 1 N).filter (fun m => a ∣ m)) := by
      intro m hm
      rw [Finset.mem_union]
      by_cases hall : ∀ a ∈ A, ¬ a ∣ m
      · exact Or.inl (Finset.mem_filter.mpr ⟨hm, hall⟩)
      · push Not at hall
        obtain ⟨a, haA, ham⟩ := hall
        exact Or.inr (Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_filter.mpr ⟨hm, ham⟩⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hmult : ∀ a ∈ A,
      (((Finset.Icc 1 N).filter (fun m => a ∣ m)).card : ℝ) ≤ (N : ℝ) * ((1 : ℝ) / (a : ℝ)) := by
    intro a ha
    have ha2 : 2 ≤ a := (hA a ha).1
    rw [card_Icc_dvd (by omega), mul_one_div]
    exact Nat.cast_div_le
  have hcoverR : (N : ℝ) ≤ (unsievedCount N A : ℝ) +
      ∑ a ∈ A, (((Finset.Icc 1 N).filter (fun m => a ∣ m)).card : ℝ) := by
    have : N ≤ unsievedCount N A + ∑ a ∈ A, ((Finset.Icc 1 N).filter (fun m => a ∣ m)).card := by
      simpa using hcover
    exact_mod_cast this
  have hsum_mult : ∑ a ∈ A, (((Finset.Icc 1 N).filter (fun m => a ∣ m)).card : ℝ) ≤
      (N : ℝ) * C := by
    calc ∑ a ∈ A, (((Finset.Icc 1 N).filter (fun m => a ∣ m)).card : ℝ)
        ≤ ∑ a ∈ A, ((N : ℝ) * ((1 : ℝ) / (a : ℝ))) := Finset.sum_le_sum hmult
      _ = (N : ℝ) * recipSum A := by dsimp [recipSum]; rw [Finset.mul_sum]
      _ ≤ (N : ℝ) * C := mul_le_mul_of_nonneg_left hsum (by positivity)
  linarith

/-- Ruzsa's lower bound (1982) for all `C ≥ 1`:
`H_C(N) ≥ c · N^{exp(1 - C)} / log N` for all sufficiently large `N` (simultaneously proving
`H_1(N) ≫ N / log N` and `liminf log(H_C(N)) / log N ≥ exp(1 - C)` for `C > 1`). -/
theorem smallSieve_lower_bound {C : ℝ} (hC : 1 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * ((N : ℝ) ^ (Real.exp (1 - C)) / Real.log (N : ℝ)) ≤ (smallSieveMin N C : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hmert⟩ := mertens_second_diff
  let c := Real.exp (-(2 * (C₁ + 1))) / 8
  have hc_pos : 0 < c := by positivity
  -- Pick `N₀` large enough so `log(4 * log N₀) ≥ C₁ + 1` and `N₀ ≥ 16`!
  let N₀ : ℕ := max 16 (Nat.ceil (Real.exp (Real.exp (C₁ + 1))) + 2)
  refine ⟨c, hc_pos, N₀, fun N hN => ?_⟩
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogN_ge : Real.exp (C₁ + 1) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp (Real.exp (C₁ + 1)) ≤ (N : ℝ) := by
      have h2 := Nat.le_ceil (Real.exp (Real.exp (C₁ + 1)))
      have h3 : (Nat.ceil (Real.exp (Real.exp (C₁ + 1))) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show Nat.ceil _ ≤ N by
          have : Nat.ceil (Real.exp (Real.exp (C₁ + 1))) + 2 ≤ N := (le_max_right _ _).trans hN
          omega)
      linarith
    calc Real.exp (C₁ + 1) = Real.log (Real.exp (Real.exp (C₁ + 1))) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hmem := Nat.sInf_mem (smallSieveMin_set_nonempty N (C := C) (by linarith))
  obtain ⟨A, hA, hsum, hcard⟩ := hmem
  dsimp [smallSieveMin]
  rw [← hcard]
  let U := unsievedCount N A
  -- Notice `1` is always unsieved, so `U ≥ 1`!
  have hU1 : 1 ≤ U := by
    have h1_mem : 1 ∈ (Finset.Icc 1 N).filter (fun m => ∀ a ∈ A, ¬ a ∣ m) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨le_refl 1, by omega⟩, fun a ha hdiv => ?_⟩
      have ha2 : 2 ≤ a := (hA a ha).1
      have := Nat.le_of_dvd (by omega) hdiv
      omega
    exact Finset.card_pos.mpr ⟨1, h1_mem⟩
  let M : ℕ := Nat.ceil (4 * (U : ℝ) * Real.log (N : ℝ))
  have hM_ge : 4 * (U : ℝ) * Real.log (N : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le_8 : (M : ℝ) ≤ 8 * (U : ℝ) * Real.log (N : ℝ) := by
    have h1 : (M : ℝ) < 4 * (U : ℝ) * Real.log (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have : (1 : ℝ) ≤ Real.exp (C₁ + 1) := Real.one_le_exp (by linarith)
      linarith
    have hU1R : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU1
    nlinarith
  have hlogM_ge : C₁ + 1 ≤ Real.log (M : ℝ) := by
    have h1 : Real.exp (C₁ + 1) ≤ (M : ℝ) := by
      have hU1R : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU1
      nlinarith
    calc C₁ + 1 = Real.log (Real.exp (C₁ + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log (M : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hM2 : 2 ≤ M := by
    have h1 : (2 : ℝ) < (M : ℝ) := by
      have : (2 : ℝ) < Real.exp (C₁ + 1) := by
        have := Real.add_one_lt_exp (show (C₁ + 1 : ℝ) ≠ 0 by linarith)
        linarith
      have hU1R : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU1
      nlinarith
    have : 2 < M := by exact_mod_cast h1
    omega
  by_cases hMN : N < M
  · -- Easy case: `4 U log N` already exceeds `N` (within factor 2)!
    have hN_le_8 : (N : ℝ) ≤ 8 * (U : ℝ) * Real.log (N : ℝ) :=
      (by exact_mod_cast (le_of_lt hMN) : (N : ℝ) ≤ (M : ℝ)).trans hM_le_8
    have hexp_le1 : Real.exp (1 - C) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hpow_le : (N : ℝ) ^ (Real.exp (1 - C)) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (Real.exp (1 - C))
          ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hexp_le1
        _ = (N : ℝ) := Real.rpow_one _
    have hc_le : c ≤ 1 / 8 := by
      dsimp [c]
      have : Real.exp (-(2 * (C₁ + 1))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have h1 : c * ((N : ℝ) ^ (Real.exp (1 - C)) / Real.log (N : ℝ)) ≤
        (1 / 8 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) :=
      mul_le_mul hc_le (div_le_div_of_nonneg_right hpow_le (le_of_lt hlogN_pos))
        (by positivity) (by norm_num)
    have h2 : (1 / 8 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) ≤ (U : ℝ) := by
      rw [show (1 / 8 : ℝ) * ((N : ℝ) / Real.log (N : ℝ)) = (N : ℝ) / (8 * Real.log (N : ℝ)) by ring]
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact h1.trans h2
  · push Not at hMN
    -- Main Ruzsa case (`2 ≤ M ≤ N`):
    -- (a) `∑_{a ∈ A, a ≤ M} 1/a ≥ 1 - U / M`
    have hlow : 1 - (U : ℝ) / (M : ℝ) ≤ ∑ a ∈ A.filter (fun a => a ≤ M), (1 : ℝ) / (a : ℝ) := by
      have hcov : Finset.Icc 1 M ⊆
          (Finset.Icc 1 N).filter (fun m => ∀ a ∈ A, ¬ a ∣ m) ∪
          (A.filter (fun a => a ≤ M)).biUnion (fun a => (Finset.Icc 1 M).filter (fun m => a ∣ m)) := by
        intro m hm
        have hmI := Finset.mem_Icc.mp hm
        rw [Finset.mem_union]
        by_cases hall : ∀ a ∈ A, ¬ a ∣ m
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmI.1, hmI.2.trans hMN⟩, hall⟩)
        · push Not at hall
          obtain ⟨a, haA, ham⟩ := hall
          have haM : a ≤ M := (Nat.le_of_dvd (by omega) ham).trans hmI.2
          exact Or.inr (Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨haA, haM⟩,
            Finset.mem_filter.mpr ⟨hm, ham⟩⟩)
      have hcard_le : M ≤ U + ∑ a ∈ A.filter (fun a => a ≤ M),
          ((Finset.Icc 1 M).filter (fun m => a ∣ m)).card := by
        have h1 := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _))
        simpa [U, unsievedCount] using h1
      have hmult : ∀ a ∈ A.filter (fun a => a ≤ M),
          (((Finset.Icc 1 M).filter (fun m => a ∣ m)).card : ℝ) ≤ (M : ℝ) * ((1 : ℝ) / (a : ℝ)) := by
        intro a ha
        have ha2 : 2 ≤ a := (hA a (Finset.mem_filter.mp ha).1).1
        rw [card_Icc_dvd (by omega), mul_one_div]; exact Nat.cast_div_le
      have h1 : (M : ℝ) ≤ (U : ℝ) + (M : ℝ) * ∑ a ∈ A.filter (fun a => a ≤ M), (1 : ℝ) / (a : ℝ) := by
        have h2 : (M : ℝ) ≤ (U : ℝ) + ∑ a ∈ A.filter (fun a => a ≤ M),
            (((Finset.Icc 1 M).filter (fun m => a ∣ m)).card : ℝ) := by exact_mod_cast hcard_le
        have h3 : ∑ a ∈ A.filter (fun a => a ≤ M), (((Finset.Icc 1 M).filter (fun m => a ∣ m)).card : ℝ) ≤
            (M : ℝ) * ∑ a ∈ A.filter (fun a => a ≤ M), (1 : ℝ) / (a : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hmult
        linarith
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 : (M : ℝ) * (1 - (U : ℝ) / (M : ℝ)) ≤
          (M : ℝ) * ∑ a ∈ A.filter (fun a => a ≤ M), (1 : ℝ) / (a : ℝ) := by
        have : (M : ℝ) * (1 - (U : ℝ) / (M : ℝ)) = (M : ℝ) - (U : ℝ) := by field_simp
        linarith
      exact le_of_mul_le_mul_left h2 hM_pos
    -- (b) `∑_{M < p ≤ N} 1/p ≤ ∑_{a ∈ A, M < a} 1/a + U / M`
    have hhigh : ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        ∑ a ∈ A.filter (fun a => ¬ a ≤ M), (1 : ℝ) / (a : ℝ) + (U : ℝ) / (M : ℝ) := by
      let P_in := ((Finset.Ioc M N).filter Nat.Prime).filter (fun p => p ∈ A)
      let P_out := ((Finset.Ioc M N).filter Nat.Prime).filter (fun p => p ∉ A)
      have hsp := (Finset.sum_filter_add_sum_filter_not ((Finset.Ioc M N).filter Nat.Prime)
        (fun p => p ∈ A) (fun p => (1 : ℝ) / (p : ℝ))).symm
      have h1 : ∑ p ∈ P_in, (1 : ℝ) / (p : ℝ) ≤ ∑ a ∈ A.filter (fun a => ¬ a ≤ M), (1 : ℝ) / (a : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro p hp
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc] at hp
        exact Finset.mem_filter.mpr ⟨hp.2, by omega⟩
      have h2 : ∑ p ∈ P_out, (1 : ℝ) / (p : ℝ) ≤ (U : ℝ) / (M : ℝ) := by
        have hsub_U : P_out ⊆ (Finset.Icc 1 N).filter (fun m => ∀ a ∈ A, ¬ a ∣ m) := by
          intro p hp
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc] at hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp.1.1.2⟩, fun a ha hdiv => ?_⟩
          have ha2 : 2 ≤ a := (hA a ha).1
          rcases (hp.1.2.eq_one_or_self_of_dvd a hdiv) with h1 | hEq
          · omega
          · exact hp.2 (hEq ▸ ha)
        have hcard_out : (P_out.card : ℝ) ≤ (U : ℝ) := by exact_mod_cast Finset.card_le_card hsub_U
        calc ∑ p ∈ P_out, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ P_out, (1 : ℝ) / (M : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hM_lt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
              exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (le_of_lt hM_lt))
          _ = (P_out.card : ℝ) * ((1 : ℝ) / (M : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (U : ℝ) * ((1 : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_right hcard_out (by positivity)
          _ = (U : ℝ) / (M : ℝ) := by ring
      linarith
    -- (c) Combine (a) + (b) with `recipSum A ≤ C` and `mertens_second_diff`!
    have hsplit_A : ∑ a ∈ A.filter (fun a => a ≤ M), (1 : ℝ) / (a : ℝ) +
        ∑ a ∈ A.filter (fun a => ¬ a ≤ M), (1 : ℝ) / (a : ℝ) = recipSum A :=
      Finset.sum_filter_add_sum_filter_not A (fun a => a ≤ M) (fun a => (1 : ℝ) / (a : ℝ))
    have h2UM : 2 * ((U : ℝ) / (M : ℝ)) ≤ 1 / Real.log (M : ℝ) := by
      have hlogM_le_N : Real.log (M : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hMN)
      have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
      have h1 : 2 * ((U : ℝ) / (M : ℝ)) ≤ 1 / (2 * Real.log (N : ℝ)) := by
        rw [show 2 * ((U : ℝ) / (M : ℝ)) = (2 * (U : ℝ)) / (M : ℝ) by ring]
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]
        linarith
      have h2 : 1 / (2 * Real.log (N : ℝ)) ≤ 1 / Real.log (M : ℝ) :=
        one_div_le_one_div_of_le hlogM_pos (by linarith)
      exact h1.trans h2
    have hm_lb : Real.log (Real.log (N : ℝ) / Real.log (M : ℝ)) - C₁ / Real.log (M : ℝ) ≤
        ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      (abs_le.mp (hmert M N hM2 hMN)).1 |> fun h => by linarith
    have hlog_ratio : Real.log (Real.log (N : ℝ) / Real.log (M : ℝ)) ≤
        (C - 1) + (C₁ + 1) / Real.log (M : ℝ) := by
      have hadd : (C₁ + 1) / Real.log (M : ℝ) = C₁ / Real.log (M : ℝ) + 1 / Real.log (M : ℝ) := by ring
      linarith
    -- Exponentiate and use `exp t ≤ 1 + 2 t` for `0 ≤ t ≤ 1`!
    have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
    have ht_le1 : (C₁ + 1) / Real.log (M : ℝ) ≤ 1 := (div_le_one hlogM_pos).mpr hlogM_ge
    have ht_nn : 0 ≤ (C₁ + 1) / Real.log (M : ℝ) := by positivity
    have hexp_t : Real.exp ((C₁ + 1) / Real.log (M : ℝ)) ≤ 1 + 2 * ((C₁ + 1) / Real.log (M : ℝ)) := by
      have hb := Real.exp_bound (x := (C₁ + 1) / Real.log (M : ℝ)) (n := 2) (by rwa [abs_of_nonneg ht_nn]) (by norm_num)
      rw [abs_le, abs_of_nonneg ht_nn] at hb
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
        mul_one, div_one] at hb
      have hsq : ((C₁ + 1) / Real.log (M : ℝ)) ^ 2 ≤ (C₁ + 1) / Real.log (M : ℝ) := by nlinarith
      norm_num at hb
      nlinarith
    have hratio : Real.log (N : ℝ) / Real.log (M : ℝ) ≤
        Real.exp (C - 1) * Real.exp ((C₁ + 1) / Real.log (M : ℝ)) := by
      rw [← Real.exp_add]
      calc Real.log (N : ℝ) / Real.log (M : ℝ)
          = Real.exp (Real.log (Real.log (N : ℝ) / Real.log (M : ℝ))) :=
            (Real.exp_log (div_pos hlogN_pos hlogM_pos)).symm
        _ ≤ Real.exp ((C - 1) + (C₁ + 1) / Real.log (M : ℝ)) := Real.exp_le_exp.mpr hlog_ratio
    have hlog_final : Real.exp (1 - C) * Real.log (N : ℝ) ≤ Real.log (M : ℝ) + 2 * (C₁ + 1) := by
      have h1 : Real.log (N : ℝ) ≤ Real.exp (C - 1) * (Real.log (M : ℝ) * Real.exp ((C₁ + 1) / Real.log (M : ℝ))) := by
        have := (div_le_iff₀ hlogM_pos).mp hratio
        linarith
      have h2 : Real.log (M : ℝ) * Real.exp ((C₁ + 1) / Real.log (M : ℝ)) ≤
          Real.log (M : ℝ) + 2 * (C₁ + 1) := by
        have h3 := mul_le_mul_of_nonneg_left hexp_t (le_of_lt hlogM_pos)
        have h4 : Real.log (M : ℝ) * (1 + 2 * ((C₁ + 1) / Real.log (M : ℝ))) =
            Real.log (M : ℝ) + 2 * (C₁ + 1) := by field_simp
        linarith
      have h3 : Real.exp (1 - C) * Real.log (N : ℝ) ≤
          Real.exp (1 - C) * (Real.exp (C - 1) * (Real.log (M : ℝ) + 2 * (C₁ + 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos _)))
      have hcancel : Real.exp (1 - C) * Real.exp (C - 1) = 1 := by
        rw [← Real.exp_add]; simp
      calc Real.exp (1 - C) * Real.log (N : ℝ)
          ≤ Real.exp (1 - C) * Real.exp (C - 1) * (Real.log (M : ℝ) + 2 * (C₁ + 1)) := by linarith
        _ = Real.log (M : ℝ) + 2 * (C₁ + 1) := by rw [hcancel, one_mul]
    -- Exponentiate one last time: `N^{exp(1-C)} ≤ M * exp(2(C₁ + 1))`!
    have hpow_le : (N : ℝ) ^ (Real.exp (1 - C)) ≤ (M : ℝ) * Real.exp (2 * (C₁ + 1)) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.rpow_def_of_pos hN_pos, mul_comm (Real.log (N : ℝ))]
      calc Real.exp (Real.exp (1 - C) * Real.log (N : ℝ))
          ≤ Real.exp (Real.log (M : ℝ) + 2 * (C₁ + 1)) := Real.exp_le_exp.mpr hlog_final
        _ = (M : ℝ) * Real.exp (2 * (C₁ + 1)) := by rw [Real.exp_add, Real.exp_log hM_pos]
    have hpow_le_U : (N : ℝ) ^ (Real.exp (1 - C)) ≤
        (8 * (U : ℝ) * Real.log (N : ℝ)) * Real.exp (2 * (C₁ + 1)) :=
      hpow_le.trans (mul_le_mul_of_nonneg_right hM_le_8 (le_of_lt (Real.exp_pos _)))
    have hrew : c * ((N : ℝ) ^ (Real.exp (1 - C)) / Real.log (N : ℝ)) =
        (N : ℝ) ^ (Real.exp (1 - C)) / (8 * Real.log (N : ℝ) * Real.exp (2 * (C₁ + 1))) := by
      dsimp [c]; rw [Real.exp_neg]; field_simp
    rw [hrew, div_le_iff₀ (by positivity)]
    linarith

/-- Ruzsa's upper bound (1982) for every `C > 1`:
for every `ε > 0`, `H_C(N) ≤ N^{exp(1 - C) + ε}` for all sufficiently large `N`. -/
theorem smallSieve_upper_bound {C : ℝ} (hC : 1 < C) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (smallSieveMin N C : ℝ) ≤ (N : ℝ) ^ (Real.exp (1 - C) + ε) := by
  obtain ⟨C₁, hC₁_pos, hmert⟩ := mertens_second_diff
  intro ε hε
  -- Choose `δ > 0` small enough so `3 δ < C - 1` and `exp(1 - C + 3 δ) ≤ exp(1 - C) + ε`!
  have hcont : ContinuousAt (fun t : ℝ => Real.exp (1 - C + 3 * t)) 0 :=
    Real.continuous_exp.continuousAt.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt)
  have h0_lt : Real.exp (1 - C + 3 * (0 : ℝ)) < Real.exp (1 - C) + ε := by simp [hε]
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let δ := min (min (δ₀ / 2) ((C - 1) / 6)) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by linarith)) (by norm_num)
  have hδ_lt_δ₀ : |δ - 0| < δ₀ := by
    rw [sub_zero, abs_of_pos hδ_pos]
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  let α := Real.exp (1 - C + 3 * δ)
  have hα_pos : 0 < α := Real.exp_pos _
  have hα_lt1 : α < 1 := by
    rw [Real.exp_lt_one_iff]
    have : δ ≤ (C - 1) / 6 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hα_lt_target : α < Real.exp (1 - C) + ε := by
    have hdist := hδ₀ hδ_lt_δ₀
    rw [Real.dist_eq] at hdist
    simp only [mul_zero, add_zero] at hdist
    have := (abs_lt.mp hdist).2
    linarith
  obtain ⟨Y₁, hY₁⟩ := ssB_recipSum_le δ hδ_pos
  -- Choose `N₀` huge enough so `y = ⌊N^α⌋` satisfies `y ≥ max Y₁ 2`, `C₁ / log y ≤ δ`,
  -- and `log(log N / log y) ≤ C - 1 - 2 δ`!
  let Y_min : ℕ := max (max Y₁ 4) (Nat.ceil (Real.exp (max (C₁ / δ) (2 / δ))) + 2)
  let N₀ : ℕ := max 16 (Nat.ceil (((Y_min : ℝ) + 2) ^ (1 / α)) + 2)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let y : ℕ := Nat.floor ((N : ℝ) ^ α)
  have hy_ge_Ymin : Y_min ≤ y := by
    have h1 : (((Y_min : ℝ) + 2) ^ (1 / α)) ≤ (N : ℝ) := by
      have h2 := Nat.le_ceil (((Y_min : ℝ) + 2) ^ (1 / α))
      have h3 : (Nat.ceil (((Y_min : ℝ) + 2) ^ (1 / α)) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show Nat.ceil (((Y_min : ℝ) + 2) ^ (1 / α)) ≤ N by
          have : Nat.ceil (((Y_min : ℝ) + 2) ^ (1 / α)) + 2 ≤ N := (le_max_right _ _).trans hN; omega)
      linarith
    have h2 : ((Y_min : ℝ) + 2) ≤ (N : ℝ) ^ α := by
      calc ((Y_min : ℝ) + 2)
          = (((Y_min : ℝ) + 2) ^ (1 / α)) ^ α := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hα_pos), Real.rpow_one]
        _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (by positivity) h1 (le_of_lt hα_pos)
    exact Nat.le_floor (by linarith)
  have hy4 : 4 ≤ y := ((le_max_right _ _).trans (le_max_left _ _)).trans hy_ge_Ymin
  have hyY₁ : Y₁ ≤ y := ((le_max_left _ _).trans (le_max_left _ _)).trans hy_ge_Ymin
  have hy_le_N : y ≤ N := by
    have h1 : (N : ℝ) ^ α ≤ (N : ℝ) := by
      calc (N : ℝ) ^ α ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (le_of_lt hα_lt1)
        _ = (N : ℝ) := Real.rpow_one _
    have h2 : (y : ℝ) ≤ (N : ℝ) := (Nat.floor_le (by positivity)).trans h1
    exact_mod_cast h2
  have hlogy_ge : max (C₁ / δ) (2 / δ) ≤ Real.log (y : ℝ) := by
    have h1 : Real.exp (max (C₁ / δ) (2 / δ)) ≤ (y : ℝ) := by
      have h2 := Nat.le_ceil (Real.exp (max (C₁ / δ) (2 / δ)))
      have h3 : (Nat.ceil (Real.exp (max (C₁ / δ) (2 / δ))) : ℝ) ≤ (y : ℝ) := by
        exact_mod_cast (show Nat.ceil _ ≤ y by
          have : Nat.ceil (Real.exp (max (C₁ / δ) (2 / δ))) + 2 ≤ Y_min := le_max_right _ _
          omega)
      linarith
    calc max (C₁ / δ) (2 / δ) = Real.log (Real.exp (max (C₁ / δ) (2 / δ))) := (Real.log_exp _).symm
      _ ≤ Real.log (y : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hC1_div : C₁ / Real.log (y : ℝ) ≤ δ := by
    have h1 : C₁ / δ ≤ Real.log (y : ℝ) := (le_max_left _ _).trans hlogy_ge
    rw [div_le_iff₀ hlogy_pos]
    have := (div_le_iff₀ hδ_pos).mp h1
    linarith
  -- Show `log(log N / log y) ≤ C - 1 - 2 δ`!
  -- Since `y > N^α - 1 ≥ N^α / 2`, `log y ≥ α log N - log 2 ≥ α log N - 1`,
  -- so `α log N / log y ≤ 1 + 1 / log y ≤ 1 + δ / 2 ≤ exp(δ)`,
  -- hence `log(log N / log y) = -log α + log(α log N / log y) ≤ (C - 1 - 3 δ) + δ = C - 1 - 2 δ`!
  have hlog_ratio : Real.log (Real.log (N : ℝ) / Real.log (y : ℝ)) ≤ C - 1 - 2 * δ := by
    have hy_gt : (N : ℝ) ^ α / 2 ≤ (y : ℝ) := by
      have h1 : (N : ℝ) ^ α - 1 < (y : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : 2 ≤ y)
      have h3 : (y : ℝ) ≤ (N : ℝ) ^ α := Nat.floor_le (by positivity)
      linarith
    have hlogy_lb : α * Real.log (N : ℝ) - 1 ≤ Real.log (y : ℝ) := by
      have h1 : Real.log ((N : ℝ) ^ α / 2) ≤ Real.log (y : ℝ) :=
        Real.log_le_log (by positivity) hy_gt
      rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hN_pos α)) (by norm_num),
        Real.log_rpow hN_pos] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      linarith
    have hratio_le : α * Real.log (N : ℝ) / Real.log (y : ℝ) ≤ Real.exp δ := by
      have h1 : α * Real.log (N : ℝ) / Real.log (y : ℝ) ≤ 1 + 1 / Real.log (y : ℝ) := by
        rw [div_le_iff₀ hlogy_pos]
        have : (1 + 1 / Real.log (y : ℝ)) * Real.log (y : ℝ) = Real.log (y : ℝ) + 1 := by field_simp
        linarith
      have h2 : 1 / Real.log (y : ℝ) ≤ δ / 2 := by
        have h3 : 2 / δ ≤ Real.log (y : ℝ) := (le_max_right _ _).trans hlogy_ge
        rw [div_le_div_iff₀ hlogy_pos (by norm_num)]
        have := (div_le_iff₀ hδ_pos).mp h3
        linarith
      have h3 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
      linarith
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlog_prod : Real.log (α * (Real.log (N : ℝ) / Real.log (y : ℝ))) ≤ δ := by
      calc Real.log (α * (Real.log (N : ℝ) / Real.log (y : ℝ)))
          = Real.log (α * Real.log (N : ℝ) / Real.log (y : ℝ)) := by rw [mul_div_assoc]
        _ ≤ Real.log (Real.exp δ) := Real.log_le_log (by positivity) hratio_le
        _ = δ := Real.log_exp δ
    rw [Real.log_mul (ne_of_gt hα_pos) (ne_of_gt (div_pos hlogN_pos hlogy_pos))] at hlog_prod
    have hlogα : Real.log α = 1 - C + 3 * δ := Real.log_exp _
    linarith
  -- Construct `S = ssB y ∪ {p prime : y < p ≤ N}` and check `recipSum S ≤ C`!
  let S := ssB y ∪ (Finset.Ioc y N).filter Nat.Prime
  have hS_range : ∀ s ∈ S, 2 ≤ s ∧ s ≤ N := by
    intro s hs
    rcases Finset.mem_union.mp hs with hsB | hsP
    · have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hsB).1
      exact ⟨hI.1, hI.2.trans hy_le_N⟩
    · have hP := (Finset.mem_filter.mp hsP).2
      have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hsP).1
      exact ⟨hP.two_le, hI.2⟩
  have hS_sum : recipSum S ≤ C := by
    have hdisj : Disjoint (ssB y) ((Finset.Ioc y N).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro s h1 h2
      have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    have hsplit : recipSum S = recipSum (ssB y) +
        ∑ p ∈ (Finset.Ioc y N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_union hdisj
    have hB_le : recipSum (ssB y) ≤ 1 + δ := hY₁ y hyY₁
    have hP_le : ∑ p ∈ (Finset.Ioc y N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ C - 1 - δ := by
      have hm := (abs_le.mp (hmert y N (by omega) hy_le_N)).2
      linarith
    linarith
  -- Apply `smallSieveMin_le` and `unsieved_ssB_union_primes`!
  have hmin_le : smallSieveMin N C ≤ (ssA y).card := by
    have h1 := smallSieveMin_le hS_range hS_sum
    have h2 : unsievedCount N S = (ssA y).card := by
      dsimp [unsievedCount]
      rw [unsieved_ssB_union_primes (by omega) hy_le_N]
    rwa [h2] at h1
  have hA_le_y : (ssA y).card ≤ y := by
    dsimp [ssA]
    simpa using Finset.card_le_card (Finset.filter_subset (fun n => ssFun n ≤ y) (Finset.Icc 1 y))
  calc (smallSieveMin N C : ℝ)
      ≤ (y : ℝ) := by exact_mod_cast (hmin_le.trans hA_le_y)
    _ ≤ (N : ℝ) ^ α := Nat.floor_le (by positivity)
    _ ≤ (N : ℝ) ^ (Real.exp (1 - C) + ε) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (le_of_lt hα_lt_target)

/-- **JSP-000644 (Erdős Problem #784 — Ruzsa 1982)**:
Complete three-regime resolution of Erdős's small sieve for composite moduli:
1. For `0 < C < 1`: `H_C(N) ≥ (1 - C) N` for all `N`.
2. For `C = 1`: `H_1(N) ≫ N / log N` for all large `N`.
3. For `C > 1`: `lim_{N → ∞} log(H_C(N)) / log N = exp(1 - C) < 1`.
4. Consequently, for every `C > 1`, Erdős's `H_C(N) ≫ N / (log N)^c` question has a **negative**
   answer: for every `c > 0` and `K > 0`, there exist arbitrarily large `N` with
   `H_C(N) < K · N / (log N)^c`. -/
theorem erdos_784 :
    (∀ C : ℝ, 0 < C → C < 1 → ∀ N : ℕ, (1 - C) * (N : ℝ) ≤ (smallSieveMin N C : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * ((N : ℝ) / Real.log (N : ℝ)) ≤ (smallSieveMin N 1 : ℝ)) ∧
    (∀ C : ℝ, 1 < C →
      Filter.Tendsto (fun N : ℕ => Real.log (smallSieveMin N C : ℝ) / Real.log (N : ℝ))
        Filter.atTop (nhds (Real.exp (1 - C)))) ∧
    (∀ C : ℝ, 1 < C → ∀ c : ℝ, 0 < c → ∀ K : ℝ, 0 < K →
      ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 2 ≤ N ∧
        (smallSieveMin N C : ℝ) < K * ((N : ℝ) / (Real.log (N : ℝ)) ^ c)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC0 _ N
    exact smallSieve_lt_one (le_of_lt hC0) N
  · obtain ⟨c, hc, N₀, hN₀⟩ := smallSieve_lower_bound (C := 1) (le_refl 1)
    refine ⟨c, hc, N₀, fun N hN => ?_⟩
    have h := hN₀ N hN
    simpa using h
  · intro C hC
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨c, hc_pos, N₁, hN₁⟩ := smallSieve_lower_bound (le_of_lt hC)
    obtain ⟨N₂, hN₂⟩ := smallSieve_upper_bound hC (ε / 2) (by positivity)
    -- Need `|log(H_C(N)) / log N - exp(1 - C)| < ε` for large `N`:
    -- Upper: `log(H_C(N)) / log N ≤ exp(1 - C) + ε / 2 < exp(1 - C) + ε`!
    -- Lower: `log(H_C(N)) / log N ≥ exp(1 - C) + (log c - log(log N)) / log N`!
    -- Since `log(log N) / log N → 0` and `log c / log N → 0`, pick `N₃` large enough!
    have hloglog : Filter.Tendsto (fun N : ℕ => (Real.log c - Real.log (Real.log (N : ℝ))) / Real.log (N : ℝ))
        Filter.atTop (nhds 0) := by
      -- Elementary: for `x = log N ≥ 1`, `log x ≤ √x` (since `log t ≤ t` at `t = √x` ⇒ `log x = 2 log √x ≤ 2 √x`)!
      rw [Metric.tendsto_atTop]
      intro η hη
      let B : ℝ := max (2 * |Real.log c| / η) ((4 / η) ^ 2) + 4
      refine ⟨Nat.ceil (Real.exp B) + 2, fun N hN => ?_⟩
      have hlogN_ge : B ≤ Real.log (N : ℝ) := by
        have h1 : Real.exp B ≤ (N : ℝ) := by
          have h2 := Nat.le_ceil (Real.exp B)
          have h3 : (Nat.ceil (Real.exp B) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ N)
          linarith
        calc B = Real.log (Real.exp B) := (Real.log_exp _).symm
          _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
      have hB_ge4 : (4 : ℝ) ≤ B := by
        dsimp [B]
        have hsq_nn : 0 ≤ (4 / η) ^ 2 := sq_nonneg _
        have := le_max_right (2 * |Real.log c| / η) ((4 / η) ^ 2)
        linarith
      have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
      have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
      have h1 : |Real.log c| / Real.log (N : ℝ) < η / 2 := by
        have hB1 : 2 * |Real.log c| / η < Real.log (N : ℝ) := by
          have := le_max_left (2 * |Real.log c| / η) ((4 / η) ^ 2); linarith
        rw [div_lt_div_iff₀ hlogN_pos (by norm_num)]
        have := (div_lt_iff₀ hη).mp hB1; linarith
      have h2 : |Real.log (Real.log (N : ℝ))| / Real.log (N : ℝ) < η / 2 := by
        have hll_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hlogN_ge1
        rw [abs_of_nonneg hll_nn]
        have hsqrt_pos : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.mpr hlogN_pos
        have hll_le : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
          have hsq : Real.log (N : ℝ) = (Real.sqrt (Real.log (N : ℝ))) ^ 2 :=
            (Real.sq_sqrt (le_of_lt hlogN_pos)).symm
          conv_lhs => rw [hsq]
          rw [Real.log_pow, Nat.cast_ofNat]
          have := Real.log_le_sub_one_of_pos hsqrt_pos
          linarith
        have hB2 : (4 / η) ^ 2 < Real.log (N : ℝ) := by
          have := le_max_right (2 * |Real.log c| / η) ((4 / η) ^ 2); linarith
        have h4_lt : 4 / η < Real.sqrt (Real.log (N : ℝ)) := by
          rw [Real.lt_sqrt (by positivity)]; exact hB2
        have hdiv_eq : 2 * Real.sqrt (Real.log (N : ℝ)) / Real.log (N : ℝ) =
            2 / Real.sqrt (Real.log (N : ℝ)) := by
          have hsq := Real.mul_self_sqrt (le_of_lt hlogN_pos)
          field_simp; linarith
        have h3 : Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ≤
            2 / Real.sqrt (Real.log (N : ℝ)) := by
          rw [← hdiv_eq]
          exact div_le_div_of_nonneg_right hll_le (le_of_lt hlogN_pos)
        have h4 : 2 / Real.sqrt (Real.log (N : ℝ)) < η / 2 := by
          rw [div_lt_div_iff₀ hsqrt_pos (by norm_num)]
          have := (div_lt_iff₀ hη).mp h4_lt; linarith
        exact h3.trans_lt h4
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hlogN_pos]
      have htri : |Real.log c - Real.log (Real.log (N : ℝ))| ≤
          |Real.log c| + |Real.log (Real.log (N : ℝ))| := abs_sub _ _
      calc |Real.log c - Real.log (Real.log (N : ℝ))| / Real.log (N : ℝ)
          ≤ (|Real.log c| + |Real.log (Real.log (N : ℝ))|) / Real.log (N : ℝ) :=
            div_le_div_of_nonneg_right htri (le_of_lt hlogN_pos)
        _ = |Real.log c| / Real.log (N : ℝ) + |Real.log (Real.log (N : ℝ))| / Real.log (N : ℝ) := by ring
        _ < η / 2 + η / 2 := add_lt_add h1 h2
        _ = η := by ring
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hloglog ε hε
    refine ⟨max (max N₁ N₂) (max N₃ 4), fun N hN => ?_⟩
    have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
    have hN2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
    have hN3 : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN4 : 4 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hH_pos : (0 : ℝ) < (smallSieveMin N C : ℝ) := by
      have h1 := hN₁ N hN1
      have h2 : 0 < c * ((N : ℝ) ^ Real.exp (1 - C) / Real.log (N : ℝ)) := by positivity
      linarith
    have hup : Real.log (smallSieveMin N C : ℝ) / Real.log (N : ℝ) ≤ Real.exp (1 - C) + ε / 2 := by
      have h1 := Real.log_le_log hH_pos (hN₂ N hN2)
      rw [Real.log_rpow hN_pos] at h1
      exact (div_le_iff₀ hlogN_pos).mpr h1
    have hlo : Real.exp (1 - C) + (Real.log c - Real.log (Real.log (N : ℝ))) / Real.log (N : ℝ) ≤
        Real.log (smallSieveMin N C : ℝ) / Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (by positivity) (hN₁ N hN1)
      rw [Real.log_mul (ne_of_gt hc_pos) (by positivity),
        Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hN_pos _)) (ne_of_gt hlogN_pos),
        Real.log_rpow hN_pos] at h1
      rw [← div_le_div_iff_of_pos_right hlogN_pos] at h1
      have h2 : (Real.log c + (Real.exp (1 - C) * Real.log (N : ℝ) - Real.log (Real.log (N : ℝ)))) /
          Real.log (N : ℝ) =
          Real.exp (1 - C) + (Real.log c - Real.log (Real.log (N : ℝ))) / Real.log (N : ℝ) := by
        field_simp; ring
      linarith
    have herr := hN₃ N hN3
    rw [Real.dist_eq, sub_zero] at herr
    have herr_lo := (abs_lt.mp herr).1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · -- Explicit disproof of Erdős's `H_C(N) ≫ N / (log N)^c` for every `C > 1`!
    intro C hC c hc K hK M
    have hα_lt1 : Real.exp (1 - C) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    let δ := (1 - Real.exp (1 - C)) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨N₁, hN₁⟩ := smallSieve_upper_bound hC (δ / 2) (by positivity)
    -- For `N` large: `H_C(N) ≤ N^{1 - 3δ/2}`, while `K * N / (log N)^c > N^{1 - δ}`!
    -- Wait: `(log N)^c / K < N^{δ/2}` iff `c * log(log N) - log K < (δ/2) * log N`!
    -- Since `log(log N) ≤ 2 * √(log N)`, pick `log N` huge enough so both `c * 2 * √(log N) < (δ/4) log N`
    -- and `-log K < (δ/4) log N`!
    let B : ℝ := max (max ((8 * c / δ) ^ 2) (4 * |Real.log K| / δ)) 4 + 4
    let N : ℕ := max (max N₁ M) (Nat.ceil (Real.exp B) + 4)
    refine ⟨N, (le_max_right _ _).trans (le_max_left _ _), ?_, ?_⟩
    · have : 4 ≤ N := by
        have := le_max_right (max N₁ M) (Nat.ceil (Real.exp B) + 4); omega
      omega
    · have hN_ge_N₁ : N₁ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
      have hN_ge4 : 4 ≤ N := by
        have := le_max_right (max N₁ M) (Nat.ceil (Real.exp B) + 4); omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogN_ge : B ≤ Real.log (N : ℝ) := by
        have h1 : Real.exp B ≤ (N : ℝ) := by
          have h2 := Nat.le_ceil (Real.exp B)
          have h3 : (Nat.ceil (Real.exp B) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (show Nat.ceil (Real.exp B) ≤ N by
              have : Nat.ceil (Real.exp B) + 4 ≤ N := le_max_right _ _; omega)
          linarith
        calc B = Real.log (Real.exp B) := (Real.log_exp _).symm
          _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
      have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hH_le : (smallSieveMin N C : ℝ) ≤ (N : ℝ) ^ (Real.exp (1 - C) + δ / 2) := hN₁ N hN_ge_N₁
      -- Show `(N : ℝ) ^ (Real.exp (1 - C) + δ / 2) < K * ((N : ℝ) / (Real.log (N : ℝ)) ^ c)` via `Real.log`!
      have hstrict : Real.log ((N : ℝ) ^ (Real.exp (1 - C) + δ / 2)) <
          Real.log (K * ((N : ℝ) / (Real.log (N : ℝ)) ^ c)) := by
        rw [Real.log_rpow hN_pos,
          Real.log_mul (ne_of_gt hK) (ne_of_gt (div_pos hN_pos (Real.rpow_pos_of_pos hlogN_pos c))),
          Real.log_div (ne_of_gt hN_pos) (ne_of_gt (Real.rpow_pos_of_pos hlogN_pos c)),
          Real.log_rpow hlogN_pos]
        -- Goal: `(exp(1 - C) + δ / 2) * log N < log K + (log N - c * log(log N))`,
        -- i.e. `c * log(log N) - log K < (3 δ / 2) * log N`!
        have hsqrt_pos : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.mpr hlogN_pos
        have hll_le : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
          have hsq : Real.log (N : ℝ) = (Real.sqrt (Real.log (N : ℝ))) ^ 2 :=
            (Real.sq_sqrt (le_of_lt hlogN_pos)).symm
          conv_lhs => rw [hsq]
          rw [Real.log_pow, Nat.cast_ofNat]
          have := Real.log_le_sub_one_of_pos hsqrt_pos
          linarith
        have hB1 : (8 * c / δ) ^ 2 < Real.log (N : ℝ) := by
          have h1 : (8 * c / δ) ^ 2 ≤ max ((8 * c / δ) ^ 2) (4 * |Real.log K| / δ) := le_max_left _ _
          have h2 : max ((8 * c / δ) ^ 2) (4 * |Real.log K| / δ) ≤
              max (max ((8 * c / δ) ^ 2) (4 * |Real.log K| / δ)) 4 := le_max_left _ _
          dsimp [B] at hlogN_ge; linarith
        have h8c : 8 * c / δ < Real.sqrt (Real.log (N : ℝ)) := by
          rw [Real.lt_sqrt (by positivity)]; exact hB1
        have hterm1 : c * Real.log (Real.log (N : ℝ)) < (δ / 4) * Real.log (N : ℝ) := by
          have h1 : c * (2 * Real.sqrt (Real.log (N : ℝ))) <
              (δ / 4) * (Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ))) := by
            have h2 := (div_lt_iff₀ hδ_pos).mp h8c
            nlinarith
          rw [Real.mul_self_sqrt (le_of_lt hlogN_pos)] at h1
          have h2 : c * Real.log (Real.log (N : ℝ)) ≤ c * (2 * Real.sqrt (Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hll_le (le_of_lt hc)
          linarith
        have hB2 : 4 * |Real.log K| / δ < Real.log (N : ℝ) := by
          have h1 : 4 * |Real.log K| / δ ≤ max ((8 * c / δ) ^ 2) (4 * |Real.log K| / δ) := le_max_right _ _
          have h2 : max ((8 * c / δ) ^ 2) (4 * |Real.log K| / δ) ≤
              max (max ((8 * c / δ) ^ 2) (4 * |Real.log K| / δ)) 4 := le_max_left _ _
          dsimp [B] at hlogN_ge; linarith
        have hterm2 : -Real.log K < (δ / 4) * Real.log (N : ℝ) := by
          have h1 := (div_lt_iff₀ hδ_pos).mp hB2
          have h2 : -Real.log K ≤ |Real.log K| := neg_le_abs _
          linarith
        have hgap : 1 - (Real.exp (1 - C) + δ / 2) = 3 * δ / 2 := by dsimp [δ]; ring
        nlinarith
      have hlt_rpow : (N : ℝ) ^ (Real.exp (1 - C) + δ / 2) <
          K * ((N : ℝ) / (Real.log (N : ℝ)) ^ c) := by
        rw [← Real.exp_log (Real.rpow_pos_of_pos hN_pos _),
          ← Real.exp_log (mul_pos hK (div_pos hN_pos (Real.rpow_pos_of_pos hlogN_pos c)))]
        exact Real.exp_lt_exp.mpr hstrict
      exact hH_le.trans_lt hlt_rpow

end JSP000644

