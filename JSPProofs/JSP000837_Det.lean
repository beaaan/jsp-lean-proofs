import JSPProofs.JSP000837_Farey

/-!
# General Determinant-Slice Counting Lemmas for JSP-000837 (Erdős #1005)

For any reduced fraction `h / s` (`1 ≤ s`, `Nat.Coprime h s`) and any determinant `e ≥ 1`
(WITHOUT requiring `Nat.Coprime e s`), this module proves lower bounds on the number of
Farey fractions `p / q ∈ F_n` satisfying `h * q - s * p = e` (left of `h / s`) or
`s * p - h * q = e` (right of `h / s`) with `L < q < U`.

Key observation: for every `d ∣ e`, the condition `d ∣ p ∧ d ∣ q` is equivalent to a
single congruence class `q ≡ d * r_{e/d} [MOD d * s]`. Möbius inversion over `d ∣ e`
therefore yields the main term `(len / s) * (φ(e) / e)` with error at most `3 * τ(e)`
uniformly for ALL `e ≥ 1`.
-/

namespace JSP000837

open scoped BigOperators ArithmeticFunction.Moebius
open ArithmeticFunction

/-- Farey fractions `p / q ∈ F_n` with `h * q = s * p + e` and `L < q < U`. -/
noncomputable def detLeftSet (h s e n : ℕ) (L U : ℝ) : Finset (ℕ × ℕ) :=
  (fareyFinset n).filter (fun p => h * p.2 = s * p.1 + e ∧ L < (p.2 : ℝ) ∧ (p.2 : ℝ) < U)

/-- Farey fractions `p / q ∈ F_n` with `s * p = h * q + e` and `L < q < U`. -/
noncomputable def detRightSet (h s e n : ℕ) (L U : ℝ) : Finset (ℕ × ℕ) :=
  (fareyFinset n).filter (fun p => s * p.1 = h * p.2 + e ∧ L < (p.2 : ℝ) ∧ (p.2 : ℝ) < U)

lemma detLeftSet_disjoint {h s n : ℕ} {L U : ℝ} {e₁ e₂ : ℕ} (hne : e₁ ≠ e₂) :
    Disjoint (detLeftSet h s e₁ n L U) (detLeftSet h s e₂ n L U) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [detLeftSet, Finset.mem_filter] at hp1 hp2
  omega

lemma detRightSet_disjoint {h s n : ℕ} {L U : ℝ} {e₁ e₂ : ℕ} (hne : e₁ ≠ e₂) :
    Disjoint (detRightSet h s e₁ n L U) (detRightSet h s e₂ n L U) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [detRightSet, Finset.mem_filter] at hp1 hp2
  omega

/-- Solution `r` to `h * r ≡ k [MOD s]` when `Nat.Coprime h s`. -/
private def solLeft (h s k : ℕ) : ℕ :=
  (((k : ℤ) * Nat.gcdA h s) % (s : ℤ)).toNat

/-- Solution `r` to `h * r + k ≡ 0 [MOD s]` when `Nat.Coprime h s`. -/
private def solRight (h s k : ℕ) : ℕ :=
  ((-(k : ℤ) * Nat.gcdA h s) % (s : ℤ)).toNat

private lemma solLeft_spec {h s : ℕ} (hs : 1 ≤ s) (hcop : Nat.Coprime h s) (k : ℕ) :
    h * solLeft h s k ≡ k [MOD s] := by
  have hsZ : (0 : ℤ) < (s : ℤ) := by omega
  have hmod_nn : 0 ≤ ((k : ℤ) * Nat.gcdA h s) % (s : ℤ) := Int.emod_nonneg _ hsZ.ne'
  have hcast : (solLeft h s k : ℤ) = ((k : ℤ) * Nat.gcdA h s) % (s : ℤ) :=
    Int.toNat_of_nonneg hmod_nn
  have hbez : (1 : ℤ) = (h : ℤ) * Nat.gcdA h s + (s : ℤ) * Nat.gcdB h s := by
    have := Nat.gcd_eq_gcd_ab h s
    rw [hcop.gcd_eq_one, Nat.cast_one] at this
    exact this
  rw [← Int.natCast_modEq_iff]
  push_cast
  rw [hcast]
  have h1 : (h : ℤ) * (((k : ℤ) * Nat.gcdA h s) % (s : ℤ)) ≡
      (h : ℤ) * ((k : ℤ) * Nat.gcdA h s) [ZMOD (s : ℤ)] :=
    Int.ModEq.mul_left _ (Int.mod_modEq _ _)
  have h2 : (h : ℤ) * ((k : ℤ) * Nat.gcdA h s) ≡ (k : ℤ) [ZMOD (s : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨(k : ℤ) * Nat.gcdB h s, ?_⟩
    linear_combination (k : ℤ) * hbez
  exact h1.trans h2

private lemma solRight_spec {h s : ℕ} (hs : 1 ≤ s) (hcop : Nat.Coprime h s) (k : ℕ) :
    h * solRight h s k + k ≡ 0 [MOD s] := by
  have hsZ : (0 : ℤ) < (s : ℤ) := by omega
  have hmod_nn : 0 ≤ (-(k : ℤ) * Nat.gcdA h s) % (s : ℤ) := Int.emod_nonneg _ hsZ.ne'
  have hcast : (solRight h s k : ℤ) = (-(k : ℤ) * Nat.gcdA h s) % (s : ℤ) :=
    Int.toNat_of_nonneg hmod_nn
  have hbez : (1 : ℤ) = (h : ℤ) * Nat.gcdA h s + (s : ℤ) * Nat.gcdB h s := by
    have := Nat.gcd_eq_gcd_ab h s
    rw [hcop.gcd_eq_one, Nat.cast_one] at this
    exact this
  rw [← Int.natCast_modEq_iff]
  push_cast
  rw [hcast]
  have h1 : (h : ℤ) * ((-(k : ℤ) * Nat.gcdA h s) % (s : ℤ)) + (k : ℤ) ≡
      (h : ℤ) * (-(k : ℤ) * Nat.gcdA h s) + (k : ℤ) [ZMOD (s : ℤ)] :=
    (Int.ModEq.mul_left _ (Int.mod_modEq _ _)).add_right _
  have h2 : (h : ℤ) * (-(k : ℤ) * Nat.gcdA h s) + (k : ℤ) ≡ 0 [ZMOD (s : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-(k : ℤ) * Nat.gcdB h s, ?_⟩
    linear_combination -(k : ℤ) * hbez
  exact h1.trans h2

/-- Count of integers in `(A, B]` congruent to `r [MOD M]` is within `2` of `(B - A) / M`. -/
private lemma card_modEq_Ioc_approx {A B M r : ℕ} (hAB : A ≤ B) (hM : 1 ≤ M) :
    |(((Finset.Ioc A B).filter (fun q => q ≡ r [MOD M])).card : ℝ) -
      ((B : ℝ) - (A : ℝ)) / (M : ℝ)| ≤ 2 := by
  have hsub : (Finset.Icc 1 A).filter (fun q => q ≡ r [MOD M]) ⊆
      (Finset.Icc 1 B).filter (fun q => q ≡ r [MOD M]) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, le_trans hq.1.2 hAB⟩, hq.2⟩
  have hsdiff : (Finset.Icc 1 B).filter (fun q => q ≡ r [MOD M]) \
      (Finset.Icc 1 A).filter (fun q => q ≡ r [MOD M]) =
      (Finset.Ioc A B).filter (fun q => q ≡ r [MOD M]) := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hqB⟩, hprop⟩, hnot⟩
      refine ⟨⟨?_, hqB⟩, hprop⟩
      by_contra hle
      exact hnot ⟨⟨by omega, by omega⟩, hprop⟩
    · rintro ⟨⟨hqA, hqB⟩, hprop⟩
      refine ⟨⟨⟨by omega, hqB⟩, hprop⟩, ?_⟩
      rintro ⟨⟨_, hle⟩, _⟩
      omega
  have hadd := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff] at hadd
  have hcast : (((Finset.Ioc A B).filter (fun q => q ≡ r [MOD M])).card : ℝ) =
      (((Finset.Icc 1 B).filter (fun q => q ≡ r [MOD M])).card : ℝ) -
      (((Finset.Icc 1 A).filter (fun q => q ≡ r [MOD M])).card : ℝ) := by
    have h : (((Finset.Ioc A B).filter (fun q => q ≡ r [MOD M])).card : ℝ) +
        (((Finset.Icc 1 A).filter (fun q => q ≡ r [MOD M])).card : ℝ) =
        (((Finset.Icc 1 B).filter (fun q => q ≡ r [MOD M])).card : ℝ) := by exact_mod_cast hadd
    linarith only [h]
  rw [hcast]
  have hB := card_modEq_Icc_approx B M r hM
  have hA := card_modEq_Icc_approx A M r hM
  have hEq : (((Finset.Icc 1 B).filter (fun q => q ≡ r [MOD M])).card : ℝ) -
      (((Finset.Icc 1 A).filter (fun q => q ≡ r [MOD M])).card : ℝ) -
      ((B : ℝ) - (A : ℝ)) / (M : ℝ) =
      ((((Finset.Icc 1 B).filter (fun q => q ≡ r [MOD M])).card : ℝ) - (B : ℝ) / (M : ℝ)) -
      ((((Finset.Icc 1 A).filter (fun q => q ≡ r [MOD M])).card : ℝ) - (A : ℝ) / (M : ℝ)) := by
    ring
  rw [hEq]
  calc |_ - _| ≤ |_| + |_| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add hB hA
    _ = 2 := by norm_num

/-- Exact Möbius-inversion count on `(A, B]` for the left determinant `h * q = s * p + e`. -/
private lemma detLeft_Ioc_count_ge {h s e A B : ℕ}
    (hs : 1 ≤ s) (he : 1 ≤ e) (hcop : Nat.Coprime h s) (hAB : A ≤ B)
    (he_lt : ∀ q ∈ Finset.Ioc A B, e < h * q) :
    (((B : ℝ) - (A : ℝ)) / (s : ℝ)) * ((Nat.totient e : ℝ) / (e : ℝ)) - 2 * (e.divisors.card : ℝ) ≤
      (((Finset.Ioc A B).filter
        (fun q => s ∣ (h * q - e) ∧ Nat.Coprime ((h * q - e) / s) q)).card : ℝ) := by
  let S := (Finset.Ioc A B).filter (fun q => s ∣ (h * q - e))
  have hmob : (((Finset.Ioc A B).filter
      (fun q => s ∣ (h * q - e) ∧ Nat.Coprime ((h * q - e) / s) q)).card : ℤ) =
      ∑ d ∈ e.divisors, (μ d : ℤ) *
        (((Finset.Ioc A B).filter (fun q => q ≡ d * solLeft h s (e / d) [MOD d * s])).card : ℤ) := by
    have h1 : (((Finset.Ioc A B).filter
        (fun q => s ∣ (h * q - e) ∧ Nat.Coprime ((h * q - e) / s) q)).card : ℤ) =
        ∑ q ∈ S, (if Nat.Coprime ((h * q - e) / s) q then (1 : ℤ) else 0) := by
      rw [← Finset.sum_filter]
      simp only [S, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    have h2 : ∀ q ∈ S,
        (if Nat.Coprime ((h * q - e) / s) q then (1 : ℤ) else 0) =
          ∑ d ∈ e.divisors, (if d ∣ ((h * q - e) / s) ∧ d ∣ q then (μ d : ℤ) else 0) := by
      intro q hq
      have hqIoc : q ∈ Finset.Ioc A B := (Finset.mem_filter.mp hq).1
      have hsdvd : s ∣ (h * q - e) := (Finset.mem_filter.mp hq).2
      have hlt := he_lt q hqIoc
      set p := (h * q - e) / s
      have hpeq : s * p + e = h * q := by
        have h1 : s * p = h * q - e := Nat.mul_div_cancel' hsdvd
        have h2 : h * q - e + e = h * q := Nat.sub_add_cancel (le_of_lt hlt)
        omega
      have hsub : e.divisors.filter (fun d => d ∣ p ∧ d ∣ q) = (Nat.gcd p q).divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        have hg0 : Nat.gcd p q ≠ 0 := by
          intro h0
          have hq0 := (Nat.gcd_eq_zero_iff.mp h0).2
          have := (Finset.mem_Ioc.mp hqIoc).1
          omega
        constructor
        · rintro ⟨_, hdp, hdq⟩
          exact ⟨Nat.dvd_gcd hdp hdq, hg0⟩
        · rintro ⟨hdg, _⟩
          have hdp : d ∣ p := dvd_trans hdg (Nat.gcd_dvd_left p q)
          have hdq : d ∣ q := dvd_trans hdg (Nat.gcd_dvd_right p q)
          have hde : d ∣ e := by
            have h1 : d ∣ s * p := dvd_mul_of_dvd_right hdp s
            have h2 : d ∣ h * q := dvd_mul_of_dvd_right hdq h
            exact (Nat.dvd_add_right h1).mp (hpeq.symm ▸ h2)
          exact ⟨⟨hde, by omega⟩, hdp, hdq⟩
      rw [← Finset.sum_filter, hsub, sum_moebius_divisors]
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ e := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 3
    ext q
    simp only [S, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hqIoc, hsdvd⟩, hdp, hdq⟩
      refine ⟨hqIoc, ?_⟩
      have hlt := he_lt q hqIoc
      rcases hdq with ⟨q', rfl⟩
      rcases hdp with ⟨p', hp'⟩
      have hpeq : s * (d * p') + e = h * (d * q') := by
        have := Nat.mul_div_cancel' hsdvd
        rw [hp'] at this
        omega
      have heeq : e = d * (e / d) := (Nat.mul_div_cancel' hd_dvd).symm
      have hcancel : h * q' = s * p' + e / d := by
        apply Nat.eq_of_mul_eq_mul_left hd_pos
        linarith
      have hmod1 : h * q' ≡ e / d [MOD s] := by
        rw [hcancel, Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
      have hmod2 : h * q' ≡ h * solLeft h s (e / d) [MOD s] :=
        hmod1.trans (solLeft_spec hs hcop (e / d)).symm
      have hmod3 : q' ≡ solLeft h s (e / d) [MOD s] :=
        Nat.ModEq.cancel_left_of_coprime hcop.symm hmod2
      exact Nat.ModEq.mul_left' d hmod3
    · rintro ⟨hqIoc, hmod⟩
      have hlt := he_lt q hqIoc
      have hdq : d ∣ q := by
        have h1 : d ∣ d * s := dvd_mul_right d s
        have h2 : q ≡ d * solLeft h s (e / d) [MOD d] := Nat.ModEq.of_dvd h1 hmod
        exact Nat.modEq_zero_iff_dvd.mp (h2.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d _)))
      rcases hdq with ⟨q', rfl⟩
      have hmod' : q' ≡ solLeft h s (e / d) [MOD s] :=
        Nat.ModEq.mul_left_cancel' hd_pos.ne' hmod
      have hmodh : h * q' ≡ e / d [MOD s] :=
        (hmod'.mul_left h).trans (solLeft_spec hs hcop (e / d))
      have heeq : e = d * (e / d) := (Nat.mul_div_cancel' hd_dvd).symm
      have hlt' : e / d < h * q' := by
        have : d * (e / d) < d * (h * q') := by linarith
        exact Nat.lt_of_mul_lt_mul_left this
      have hsdvd' : s ∣ (h * q' - e / d) :=
        (Nat.modEq_iff_dvd' (le_of_lt hlt')).mp hmodh.symm
      rcases hsdvd' with ⟨p', hp'⟩
      have hdiff : h * (d * q') - e = s * (d * p') := by
        have h1 : h * q' = s * p' + e / d := by omega
        have h2 : h * (d * q') = s * (d * p') + e := by nlinarith only [h1, heeq]
        omega
      refine ⟨⟨hqIoc, ⟨d * p', hdiff⟩⟩, ?_, ⟨q', rfl⟩⟩
      rw [hdiff, Nat.mul_div_cancel_left _ (by omega : 0 < s)]
      exact ⟨p', rfl⟩
  have hmobR : (((Finset.Ioc A B).filter
      (fun q => s ∣ (h * q - e) ∧ Nat.Coprime ((h * q - e) / s) q)).card : ℝ) =
      ∑ d ∈ e.divisors, ((μ d : ℤ) : ℝ) *
        (((Finset.Ioc A B).filter (fun q => q ≡ d * solLeft h s (e / d) [MOD d * s])).card : ℝ) := by
    exact_mod_cast hmob
  have hdiff_le : |(((Finset.Ioc A B).filter
      (fun q => s ∣ (h * q - e) ∧ Nat.Coprime ((h * q - e) / s) q)).card : ℝ) -
      (((B : ℝ) - (A : ℝ)) / (s : ℝ)) * ((Nat.totient e : ℝ) / (e : ℝ))| ≤
      2 * (e.divisors.card : ℝ) := by
    rw [hmobR, ← sum_moebius_div_eq_totient_div e he, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ e.divisors, _|
        ≤ ∑ d ∈ e.divisors, |((μ d : ℤ) : ℝ) *
            (((Finset.Ioc A B).filter (fun q => q ≡ d * solLeft h s (e / d) [MOD d * s])).card : ℝ) -
            ((B : ℝ) - (A : ℝ)) / (s : ℝ) * (((μ d : ℤ) : ℝ) / (d : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ e.divisors, (2 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
          have hfac : ((μ d : ℤ) : ℝ) *
              (((Finset.Ioc A B).filter (fun q => q ≡ d * solLeft h s (e / d) [MOD d * s])).card : ℝ) -
              ((B : ℝ) - (A : ℝ)) / (s : ℝ) * (((μ d : ℤ) : ℝ) / (d : ℝ)) =
              ((μ d : ℤ) : ℝ) *
              ((((Finset.Ioc A B).filter (fun q => q ≡ d * solLeft h s (e / d) [MOD d * s])).card : ℝ) -
                ((B : ℝ) - (A : ℝ)) / ((d * s : ℕ) : ℝ)) := by
            push_cast; ring
          rw [hfac, abs_mul]
          have hmu : |((μ d : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have herr := card_modEq_Ioc_approx (M := d * s) (r := d * solLeft h s (e / d)) hAB (by nlinarith)
          calc |((μ d : ℤ) : ℝ)| * |_| ≤ 1 * 2 := mul_le_mul hmu herr (abs_nonneg _) zero_le_one
            _ = 2 := one_mul 2
      _ = 2 * (e.divisors.card : ℝ) := by simp [mul_comm]
  linarith [(abs_le.mp hdiff_le).1]

/-- Exact Möbius-inversion count on `(A, B]` for the right determinant `s * p = h * q + e`. -/
private lemma detRight_Ioc_count_ge {h s e A B : ℕ}
    (hs : 1 ≤ s) (he : 1 ≤ e) (hcop : Nat.Coprime h s) (hAB : A ≤ B) :
    (((B : ℝ) - (A : ℝ)) / (s : ℝ)) * ((Nat.totient e : ℝ) / (e : ℝ)) - 2 * (e.divisors.card : ℝ) ≤
      (((Finset.Ioc A B).filter
        (fun q => s ∣ (h * q + e) ∧ Nat.Coprime ((h * q + e) / s) q)).card : ℝ) := by
  let S := (Finset.Ioc A B).filter (fun q => s ∣ (h * q + e))
  have hmob : (((Finset.Ioc A B).filter
      (fun q => s ∣ (h * q + e) ∧ Nat.Coprime ((h * q + e) / s) q)).card : ℤ) =
      ∑ d ∈ e.divisors, (μ d : ℤ) *
        (((Finset.Ioc A B).filter (fun q => q ≡ d * solRight h s (e / d) [MOD d * s])).card : ℤ) := by
    have h1 : (((Finset.Ioc A B).filter
        (fun q => s ∣ (h * q + e) ∧ Nat.Coprime ((h * q + e) / s) q)).card : ℤ) =
        ∑ q ∈ S, (if Nat.Coprime ((h * q + e) / s) q then (1 : ℤ) else 0) := by
      rw [← Finset.sum_filter]
      simp only [S, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    have h2 : ∀ q ∈ S,
        (if Nat.Coprime ((h * q + e) / s) q then (1 : ℤ) else 0) =
          ∑ d ∈ e.divisors, (if d ∣ ((h * q + e) / s) ∧ d ∣ q then (μ d : ℤ) else 0) := by
      intro q hq
      have hqIoc : q ∈ Finset.Ioc A B := (Finset.mem_filter.mp hq).1
      have hsdvd : s ∣ (h * q + e) := (Finset.mem_filter.mp hq).2
      set p := (h * q + e) / s
      have hpeq : s * p = h * q + e := Nat.mul_div_cancel' hsdvd
      have hsub : e.divisors.filter (fun d => d ∣ p ∧ d ∣ q) = (Nat.gcd p q).divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors]
        have hg0 : Nat.gcd p q ≠ 0 := by
          intro h0
          have hq0 := (Nat.gcd_eq_zero_iff.mp h0).2
          have := (Finset.mem_Ioc.mp hqIoc).1
          omega
        constructor
        · rintro ⟨_, hdp, hdq⟩
          exact ⟨Nat.dvd_gcd hdp hdq, hg0⟩
        · rintro ⟨hdg, _⟩
          have hdp : d ∣ p := dvd_trans hdg (Nat.gcd_dvd_left p q)
          have hdq : d ∣ q := dvd_trans hdg (Nat.gcd_dvd_right p q)
          have hde : d ∣ e := by
            have h1 : d ∣ s * p := dvd_mul_of_dvd_right hdp s
            have h2 : d ∣ h * q := dvd_mul_of_dvd_right hdq h
            exact (Nat.dvd_add_right h2).mp (hpeq ▸ h1)
          exact ⟨⟨hde, by omega⟩, hdp, hdq⟩
      rw [← Finset.sum_filter, hsub, sum_moebius_divisors]
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ e := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 3
    ext q
    simp only [S, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hqIoc, hsdvd⟩, hdp, hdq⟩
      refine ⟨hqIoc, ?_⟩
      rcases hdq with ⟨q', rfl⟩
      rcases hdp with ⟨p', hp'⟩
      have hpeq : s * (d * p') = h * (d * q') + e := by
        have := Nat.mul_div_cancel' hsdvd
        rw [hp'] at this
        exact this
      have heeq : e = d * (e / d) := (Nat.mul_div_cancel' hd_dvd).symm
      have hcancel : h * q' + e / d = s * p' := by
        apply Nat.eq_of_mul_eq_mul_left hd_pos
        linarith
      have hmod1 : h * q' + e / d ≡ 0 [MOD s] := by
        rw [hcancel]
        exact Nat.modEq_zero_iff_dvd.mpr ⟨p', rfl⟩
      have hmod2 : h * q' + e / d ≡ h * solRight h s (e / d) + e / d [MOD s] :=
        hmod1.trans (solRight_spec hs hcop (e / d)).symm
      have hmod3 : h * q' ≡ h * solRight h s (e / d) [MOD s] :=
        Nat.ModEq.add_right_cancel' (e / d) hmod2
      have hmod4 : q' ≡ solRight h s (e / d) [MOD s] :=
        Nat.ModEq.cancel_left_of_coprime hcop.symm hmod3
      exact Nat.ModEq.mul_left' d hmod4
    · rintro ⟨hqIoc, hmod⟩
      have hdq : d ∣ q := by
        have h1 : d ∣ d * s := dvd_mul_right d s
        have h2 : q ≡ d * solRight h s (e / d) [MOD d] := Nat.ModEq.of_dvd h1 hmod
        exact Nat.modEq_zero_iff_dvd.mp (h2.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d _)))
      rcases hdq with ⟨q', rfl⟩
      have hmod' : q' ≡ solRight h s (e / d) [MOD s] :=
        Nat.ModEq.mul_left_cancel' hd_pos.ne' hmod
      have hmodh : h * q' + e / d ≡ 0 [MOD s] :=
        ((hmod'.mul_left h).add_right (e / d)).trans (solRight_spec hs hcop (e / d))
      have heeq : e = d * (e / d) := (Nat.mul_div_cancel' hd_dvd).symm
      have hsdvd' : s ∣ (h * q' + e / d) := Nat.modEq_zero_iff_dvd.mp hmodh
      rcases hsdvd' with ⟨p', hp'⟩
      have hsum : h * (d * q') + e = s * (d * p') := by nlinarith only [hp', heeq]
      refine ⟨⟨hqIoc, ⟨d * p', hsum⟩⟩, ?_, ⟨q', rfl⟩⟩
      rw [hsum, Nat.mul_div_cancel_left _ (by omega : 0 < s)]
      exact ⟨p', rfl⟩
  have hmobR : (((Finset.Ioc A B).filter
      (fun q => s ∣ (h * q + e) ∧ Nat.Coprime ((h * q + e) / s) q)).card : ℝ) =
      ∑ d ∈ e.divisors, ((μ d : ℤ) : ℝ) *
        (((Finset.Ioc A B).filter (fun q => q ≡ d * solRight h s (e / d) [MOD d * s])).card : ℝ) := by
    exact_mod_cast hmob
  have hdiff_le : |(((Finset.Ioc A B).filter
      (fun q => s ∣ (h * q + e) ∧ Nat.Coprime ((h * q + e) / s) q)).card : ℝ) -
      (((B : ℝ) - (A : ℝ)) / (s : ℝ)) * ((Nat.totient e : ℝ) / (e : ℝ))| ≤
      2 * (e.divisors.card : ℝ) := by
    rw [hmobR, ← sum_moebius_div_eq_totient_div e he, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ e.divisors, _|
        ≤ ∑ d ∈ e.divisors, |((μ d : ℤ) : ℝ) *
            (((Finset.Ioc A B).filter (fun q => q ≡ d * solRight h s (e / d) [MOD d * s])).card : ℝ) -
            ((B : ℝ) - (A : ℝ)) / (s : ℝ) * (((μ d : ℤ) : ℝ) / (d : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ e.divisors, (2 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
          have hfac : ((μ d : ℤ) : ℝ) *
              (((Finset.Ioc A B).filter (fun q => q ≡ d * solRight h s (e / d) [MOD d * s])).card : ℝ) -
              ((B : ℝ) - (A : ℝ)) / (s : ℝ) * (((μ d : ℤ) : ℝ) / (d : ℝ)) =
              ((μ d : ℤ) : ℝ) *
              ((((Finset.Ioc A B).filter (fun q => q ≡ d * solRight h s (e / d) [MOD d * s])).card : ℝ) -
                ((B : ℝ) - (A : ℝ)) / ((d * s : ℕ) : ℝ)) := by
            push_cast; ring
          rw [hfac, abs_mul]
          have hmu : |((μ d : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have herr := card_modEq_Ioc_approx (M := d * s) (r := d * solRight h s (e / d)) hAB (by nlinarith)
          calc |((μ d : ℤ) : ℝ)| * |_| ≤ 1 * 2 := mul_le_mul hmu herr (abs_nonneg _) zero_le_one
            _ = 2 := one_mul 2
      _ = 2 * (e.divisors.card : ℝ) := by simp [mul_comm]
  linarith [(abs_le.mp hdiff_le).1]

/-- Main lower bound on `detLeftSet h s e n L U` for ALL `e ≥ 1` (no `Nat.Coprime e s` needed). -/
theorem detLeftSet_card_ge {h s e n : ℕ} {L U : ℝ}
    (hs : 1 ≤ s) (hh1 : 1 ≤ h) (hhs : h ≤ s) (hcop : Nat.Coprime h s) (he : 1 ≤ e)
    (hL_ge : (e : ℝ) / (h : ℝ) ≤ L) :
    (max (min (n : ℝ) U - L) 0 / (s : ℝ)) * ((Nat.totient e : ℝ) / (e : ℝ)) -
      3 * (e.divisors.card : ℝ) ≤ ((detLeftSet h s e n L U).card : ℝ) := by
  have hL : 0 ≤ L := le_trans (by positivity) hL_ge
  have hdiv1 : (1 : ℝ) ≤ (e.divisors.card : ℝ) := by
    have : 1 ∈ e.divisors := Nat.one_mem_divisors.mpr (by omega)
    have : 1 ≤ e.divisors.card := Finset.card_pos.mpr ⟨1, this⟩
    exact_mod_cast this
  have hs1R : (1 : ℝ) / (s : ℝ) ≤ (e.divisors.card : ℝ) := by
    have : (1 : ℝ) / (s : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hs
    linarith only [this, hdiv1]
  by_cases hpos : min (n : ℝ) U - L ≤ 1
  · have hmax : max (min (n : ℝ) U - L) 0 ≤ 1 := max_le hpos zero_le_one
    have hphi : (Nat.totient e : ℝ) / (e : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.totient_le e
    have hterm : max (min (n : ℝ) U - L) 0 / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) ≤
        (1 : ℝ) / (s : ℝ) := by
      calc _ ≤ max (min (n : ℝ) U - L) 0 / (s : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hphi (by positivity)
        _ = max (min (n : ℝ) U - L) 0 / (s : ℝ) := mul_one _
        _ ≤ 1 / (s : ℝ) := div_le_div_of_nonneg_right hmax (by positivity)
    have hcard_nn : (0 : ℝ) ≤ ((detLeftSet h s e n L U).card : ℝ) := Nat.cast_nonneg _
    linarith only [hterm, hs1R, hdiv1, hcard_nn]
  · push Not at hpos
    have hmax : max (min (n : ℝ) U - L) 0 = min (n : ℝ) U - L := max_eq_left (by linarith only [hpos])
    rw [hmax]
    have hU1 : 1 < U := by
      have : min (n : ℝ) U ≤ U := min_le_right _ _
      linarith only [hL, hpos, this]
    have hceil_ge : 1 ≤ ⌈U⌉₊ := by
      have : 0 < ⌈U⌉₊ := Nat.ceil_pos.mpr (by linarith only [hU1])
      omega
    set A := ⌊L⌋₊
    set B := min n (⌈U⌉₊ - 1)
    have hAL : (A : ℝ) ≤ L := Nat.floor_le hL
    have hBU : min (n : ℝ) U - 1 ≤ (B : ℝ) := by
      dsimp only [B]
      rw [Nat.cast_min]
      apply le_min
      · exact le_trans (by linarith only [min_le_left (n : ℝ) U]) le_rfl
      · have hcu : U ≤ (⌈U⌉₊ : ℝ) := Nat.le_ceil U
        have hcast : ((⌈U⌉₊ - 1 : ℕ) : ℝ) = (⌈U⌉₊ : ℝ) - 1 := by simpa using Nat.cast_sub hceil_ge
        rw [hcast]
        have : min (n : ℝ) U ≤ U := min_le_right _ _
        linarith only [hcu, this]
    have hAB : A ≤ B := by
      have : (A : ℝ) ≤ (B : ℝ) := by linarith only [hAL, hBU, hpos]
      exact_mod_cast this
    have he_lt : ∀ q ∈ Finset.Ioc A B, e < h * q := by
      intro q hq
      have hLq : L < (q : ℝ) := (Nat.floor_lt hL).mp (Finset.mem_Ioc.mp hq).1
      have hhh : (0 : ℝ) < (h : ℝ) := by positivity
      have h1 : (e : ℝ) / (h : ℝ) < (q : ℝ) := lt_of_le_of_lt hL_ge hLq
      have h2 : (e : ℝ) < (h : ℝ) * (q : ℝ) := by
        have := (div_lt_iff₀ hhh).mp h1; linarith
      exact_mod_cast h2
    -- Inject {q ∈ Ioc A B | s ∣ (h*q - e) ∧ Coprime ((h*q - e)/s) q} into detLeftSet
    have hcard_le : ((Finset.Ioc A B).filter
        (fun q => s ∣ (h * q - e) ∧ Nat.Coprime ((h * q - e) / s) q)).card ≤
        (detLeftSet h s e n L U).card := by
      apply Finset.card_le_card_of_injOn (fun q => ((h * q - e) / s, q))
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_filter] at hq
        rw [Finset.mem_coe, detLeftSet, Finset.mem_filter, mem_fareyFinset]
        have hqIoc := hq.1
        have hlt := he_lt q hqIoc
        have hqA := (Finset.mem_Ioc.mp hqIoc).1
        have hqB := (Finset.mem_Ioc.mp hqIoc).2
        have hLq : L < (q : ℝ) := (Nat.floor_lt hL).mp hqA
        have hqU : (q : ℝ) < U := by
          have : q ≤ ⌈U⌉₊ - 1 := le_trans hqB (Nat.min_le_right _ _)
          have : q < ⌈U⌉₊ := by omega
          exact Nat.lt_ceil.mp this
        have hqn : q ≤ n := le_trans hqB (Nat.min_le_left _ _)
        have hpeq : h * q = s * ((h * q - e) / s) + e := by
          have := Nat.mul_div_cancel' hq.2.1
          omega
        have hq1 : 1 ≤ q := Nat.one_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hqA)
        have hple : (h * q - e) / s ≤ q := by nlinarith
        exact ⟨⟨hq1, hqn, hple, hq.2.2⟩, hpeq, hLq, hqU⟩
      · intro q₁ _ q₂ _ hEq
        exact (Prod.mk.inj hEq).2
    have hstep := detLeft_Ioc_count_ge hs he hcop hAB he_lt
    have hcardR : (((Finset.Ioc A B).filter
        (fun q => s ∣ (h * q - e) ∧ Nat.Coprime ((h * q - e) / s) q)).card : ℝ) ≤
        ((detLeftSet h s e n L U).card : ℝ) := by exact_mod_cast hcard_le
    have hphi : (Nat.totient e : ℝ) / (e : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.totient_le e
    have hlen : (min (n : ℝ) U - L) - 1 ≤ (B : ℝ) - (A : ℝ) := by linarith only [hAL, hBU]
    have hmain : (min (n : ℝ) U - L) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) - 1 / (s : ℝ) ≤
        ((B : ℝ) - (A : ℝ)) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by
      have h1 : ((min (n : ℝ) U - L) - 1) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) ≤
          ((B : ℝ) - (A : ℝ)) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right hlen (by positivity)
      have h2 : (1 : ℝ) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) ≤ 1 / (s : ℝ) := by
        calc _ ≤ (1 : ℝ) / (s : ℝ) * 1 := mul_le_mul_of_nonneg_left hphi (by positivity)
          _ = 1 / (s : ℝ) := mul_one _
      have h3 : ((min (n : ℝ) U - L) - 1) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) =
          (min (n : ℝ) U - L) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) -
          1 / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by ring
      linarith only [h1, h2, h3]
    linarith only [hstep, hcardR, hmain, hs1R]

/-- Main lower bound on `detRightSet h s e n L U` for ALL `e ≥ 1` (no `Nat.Coprime e s` needed). -/
theorem detRightSet_card_ge {h s e n : ℕ} {L U : ℝ}
    (hhs : h < s) (hcop : Nat.Coprime h s) (he : 1 ≤ e)
    (hL_ge : (e : ℝ) / ((s - h : ℕ) : ℝ) ≤ L) :
    (max (min (n : ℝ) U - L) 0 / (s : ℝ)) * ((Nat.totient e : ℝ) / (e : ℝ)) -
      3 * (e.divisors.card : ℝ) ≤ ((detRightSet h s e n L U).card : ℝ) := by
  have hs : 1 ≤ s := by omega
  have hsh_pos : (0 : ℝ) < ((s - h : ℕ) : ℝ) := by
    have : 1 ≤ s - h := by omega
    positivity
  have hL : 0 ≤ L := le_trans (by positivity) hL_ge
  have hdiv1 : (1 : ℝ) ≤ (e.divisors.card : ℝ) := by
    have : 1 ∈ e.divisors := Nat.one_mem_divisors.mpr (by omega)
    have : 1 ≤ e.divisors.card := Finset.card_pos.mpr ⟨1, this⟩
    exact_mod_cast this
  have hs1R : (1 : ℝ) / (s : ℝ) ≤ (e.divisors.card : ℝ) := by
    have : (1 : ℝ) / (s : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hs
    linarith only [this, hdiv1]
  by_cases hpos : min (n : ℝ) U - L ≤ 1
  · have hmax : max (min (n : ℝ) U - L) 0 ≤ 1 := max_le hpos zero_le_one
    have hphi : (Nat.totient e : ℝ) / (e : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.totient_le e
    have hterm : max (min (n : ℝ) U - L) 0 / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) ≤
        (1 : ℝ) / (s : ℝ) := by
      calc _ ≤ max (min (n : ℝ) U - L) 0 / (s : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hphi (by positivity)
        _ = max (min (n : ℝ) U - L) 0 / (s : ℝ) := mul_one _
        _ ≤ 1 / (s : ℝ) := div_le_div_of_nonneg_right hmax (by positivity)
    have hcard_nn : (0 : ℝ) ≤ ((detRightSet h s e n L U).card : ℝ) := Nat.cast_nonneg _
    linarith only [hterm, hs1R, hdiv1, hcard_nn]
  · push Not at hpos
    have hmax : max (min (n : ℝ) U - L) 0 = min (n : ℝ) U - L := max_eq_left (by linarith only [hpos])
    rw [hmax]
    have hU1 : 1 < U := by
      have : min (n : ℝ) U ≤ U := min_le_right _ _
      linarith only [hL, hpos, this]
    have hceil_ge : 1 ≤ ⌈U⌉₊ := by
      have : 0 < ⌈U⌉₊ := Nat.ceil_pos.mpr (by linarith only [hU1])
      omega
    set A := ⌊L⌋₊
    set B := min n (⌈U⌉₊ - 1)
    have hAL : (A : ℝ) ≤ L := Nat.floor_le hL
    have hBU : min (n : ℝ) U - 1 ≤ (B : ℝ) := by
      dsimp only [B]
      rw [Nat.cast_min]
      apply le_min
      · exact le_trans (by linarith only [min_le_left (n : ℝ) U]) le_rfl
      · have hcu : U ≤ (⌈U⌉₊ : ℝ) := Nat.le_ceil U
        have hcast : ((⌈U⌉₊ - 1 : ℕ) : ℝ) = (⌈U⌉₊ : ℝ) - 1 := by simpa using Nat.cast_sub hceil_ge
        rw [hcast]
        have : min (n : ℝ) U ≤ U := min_le_right _ _
        linarith only [hcu, this]
    have hAB : A ≤ B := by
      have : (A : ℝ) ≤ (B : ℝ) := by linarith only [hAL, hBU, hpos]
      exact_mod_cast this
    have hcard_le : ((Finset.Ioc A B).filter
        (fun q => s ∣ (h * q + e) ∧ Nat.Coprime ((h * q + e) / s) q)).card ≤
        (detRightSet h s e n L U).card := by
      apply Finset.card_le_card_of_injOn (fun q => ((h * q + e) / s, q))
      · intro q hq
        rw [Finset.mem_coe, Finset.mem_filter] at hq
        rw [Finset.mem_coe, detRightSet, Finset.mem_filter, mem_fareyFinset]
        have hqIoc := hq.1
        have hqA := (Finset.mem_Ioc.mp hqIoc).1
        have hqB := (Finset.mem_Ioc.mp hqIoc).2
        have hLq : L < (q : ℝ) := (Nat.floor_lt hL).mp hqA
        have hqU : (q : ℝ) < U := by
          have : q ≤ ⌈U⌉₊ - 1 := le_trans hqB (Nat.min_le_right _ _)
          have : q < ⌈U⌉₊ := by omega
          exact Nat.lt_ceil.mp this
        have hqn : q ≤ n := le_trans hqB (Nat.min_le_left _ _)
        have hpeq : s * ((h * q + e) / s) = h * q + e := Nat.mul_div_cancel' hq.2.1
        have he_lt_sh : e < (s - h) * q := by
          have h1 : (e : ℝ) / ((s - h : ℕ) : ℝ) < (q : ℝ) := lt_of_le_of_lt hL_ge hLq
          have h2 : (e : ℝ) < ((s - h : ℕ) : ℝ) * (q : ℝ) := by
            have := (div_lt_iff₀ hsh_pos).mp h1; linarith
          exact_mod_cast h2
        have hq1 : 1 ≤ q := Nat.one_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hqA)
        have hple : (h * q + e) / s ≤ q := by
          have hshq : (s - h) * q + h * q = s * q := by
            rw [← add_mul, Nat.sub_add_cancel (le_of_lt hhs)]
          nlinarith
        exact ⟨⟨hq1, hqn, hple, hq.2.2⟩, hpeq, hLq, hqU⟩
      · intro q₁ _ q₂ _ hEq
        exact (Prod.mk.inj hEq).2
    have hstep := detRight_Ioc_count_ge (h := h) hs he hcop hAB
    have hcardR : (((Finset.Ioc A B).filter
        (fun q => s ∣ (h * q + e) ∧ Nat.Coprime ((h * q + e) / s) q)).card : ℝ) ≤
        ((detRightSet h s e n L U).card : ℝ) := by exact_mod_cast hcard_le
    have hphi : (Nat.totient e : ℝ) / (e : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.totient_le e
    have hlen : (min (n : ℝ) U - L) - 1 ≤ (B : ℝ) - (A : ℝ) := by linarith only [hAL, hBU]
    have hmain : (min (n : ℝ) U - L) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) - 1 / (s : ℝ) ≤
        ((B : ℝ) - (A : ℝ)) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by
      have h1 : ((min (n : ℝ) U - L) - 1) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) ≤
          ((B : ℝ) - (A : ℝ)) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right hlen (by positivity)
      have h2 : (1 : ℝ) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) ≤ 1 / (s : ℝ) := by
        calc _ ≤ (1 : ℝ) / (s : ℝ) * 1 := mul_le_mul_of_nonneg_left hphi (by positivity)
          _ = 1 / (s : ℝ) := mul_one _
      have h3 : ((min (n : ℝ) U - L) - 1) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) =
          (min (n : ℝ) U - L) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) -
          1 / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by ring
      linarith only [h1, h2, h3]
    linarith only [hstep, hcardR, hmain, hs1R]

end JSP000837
