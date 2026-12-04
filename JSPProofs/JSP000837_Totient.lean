import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# JSP-000837 (Aux 1): Weighted Totient Increment Lemma

Elementary, self-contained proof of the totient sum increment bound used in the
resolution of Erdős Problem #1005 (Mayer–Erdős–van Doorn–Cipollini):

For `x > 0`, define
  `S(x) = ∑_{1 ≤ e < x} (1 - e / x) * (φ(e) / e)`
and `S(x) = 0` for `x ≤ 0`.

We prove (without derivatives or integrals, using only finite telescoping and
quadratic algebra):
1. `Phi_ge_quad1`: `m * (m + 1) ≤ 4 * Φ(m)` for all `m ≥ 1`;
2. `Phi_ge_quad2`: `(m + 1)^2 ≤ 4 * Φ(m)` for all `m ≥ 7`;
3. `S_increment_ge`: if `x ≥ 1` and `y ≥ 1`, then `S(x + y) - S(x) ≥ y / 4`;
4. `S_increment_ge_two`: if `x ≥ 0` and `y ≥ 2`, then `S(x + y) - S(x) ≥ y / 4`;
5. `S_ge_quarter`: for every `x ≥ 2`, `S(x) ≥ x / 4`.
-/

namespace JSP000837

open Finset BigOperators

/-- Cumulative Euler totient sum `Φ(m) = ∑_{j=1}^m φ(j)`. -/
def Phi (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 m, Nat.totient j

/-- Cumulative `φ(j) / j` sum `A(m) = ∑_{j=1}^m φ(j) / j`. -/
noncomputable def A_sum (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, (Nat.totient j : ℝ) / (j : ℝ)

/-- Weighted totient sum `S(x) = ∑_{1 ≤ e < x} (1 - e / x) * (φ(e) / e)`. -/
noncomputable def S_tot (x : ℝ) : ℝ :=
  ∑ e ∈ Finset.Ico 1 ⌈x⌉₊, (1 - (e : ℝ) / x) * ((Nat.totient e : ℝ) / (e : ℝ))

/-- Auxiliary function `F(x) = S(x) - x / 4`. -/
noncomputable def F_tot (x : ℝ) : ℝ :=
  S_tot x - x / 4

/-! ### Step 1: Elementary lower bounds on `Phi m` -/

private def coprimePairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => Nat.Coprime p.1 p.2)

private lemma card_coprime_lt (k : ℕ) (hk : 2 ≤ k) :
    ((Finset.Icc 1 (k - 1)).filter (fun u => Nat.Coprime u k)).card = Nat.totient k := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hu2⟩, hcop⟩
    exact ⟨by omega, hcop.symm⟩
  · rintro ⟨hu, hcop⟩
    refine ⟨⟨?_, by omega⟩, hcop.symm⟩
    by_contra h0
    have hu0 : u = 0 := by omega
    subst hu0
    have : k = 1 := by simpa [Nat.coprime_zero_right] using hcop
    omega

private lemma coprimePairs_card_succ (m : ℕ) (hm : 1 ≤ m) :
    (coprimePairs (m + 1)).card = (coprimePairs m).card + 2 * Nat.totient (m + 1) := by
  have hsub : coprimePairs m ⊆ coprimePairs (m + 1) := by
    intro p hp
    simp only [coprimePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1, by omega⟩, ⟨hp.1.2.1, by omega⟩⟩, hp.2⟩
  have hdiff : (coprimePairs (m + 1) \ coprimePairs m) =
      ((Finset.Icc 1 m).filter (fun u => Nat.Coprime u (m + 1))).image (fun u => (u, m + 1)) ∪
      ((Finset.Icc 1 m).filter (fun v => Nat.Coprime v (m + 1))).image (fun v => (m + 1, v)) := by
    ext ⟨u, v⟩
    simp only [coprimePairs, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hcop⟩, hnot⟩
      have hne_both : ¬ (u = m + 1 ∧ v = m + 1) := by
        rintro ⟨rfl, rfl⟩
        have : m + 1 = 1 := by simpa [Nat.coprime_self] using hcop
        omega
      by_cases hu : u = m + 1
      · right
        refine ⟨v, ⟨⟨hv1, ?_⟩, ?_⟩, ?_⟩
        · omega
        · rw [hu] at hcop; exact hcop.symm
        · exact Prod.ext hu.symm rfl
      · left
        have hv : v = m + 1 := by
          by_contra hv'
          exact hnot ⟨⟨⟨hu1, by omega⟩, ⟨hv1, by omega⟩⟩, hcop⟩
        refine ⟨u, ⟨⟨hu1, by omega⟩, ?_⟩, Prod.ext rfl hv.symm⟩
        rw [hv] at hcop; exact hcop
    · rintro (⟨u', ⟨⟨hu1, hu2⟩, hcop⟩, hEq⟩ | ⟨v', ⟨⟨hv1, hv2⟩, hcop⟩, hEq⟩)
      · cases hEq
        refine ⟨⟨⟨⟨hu1, by omega⟩, ⟨by omega, le_rfl⟩⟩, hcop⟩, ?_⟩
        rintro ⟨⟨_, ⟨_, hle⟩⟩, _⟩; omega
      · cases hEq
        refine ⟨⟨⟨⟨by omega, le_rfl⟩, ⟨hv1, by omega⟩⟩, hcop.symm⟩, ?_⟩
        rintro ⟨⟨⟨_, hle⟩, _⟩, _⟩; omega
  have hdisj : Disjoint
      (((Finset.Icc 1 m).filter (fun u => Nat.Coprime u (m + 1))).image (fun u => (u, m + 1)))
      (((Finset.Icc 1 m).filter (fun v => Nat.Coprime v (m + 1))).image (fun v => (m + 1, v))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨v, hv, hEq⟩
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu hv
    have : u = m + 1 := (Prod.mk.inj hEq).1.symm
    omega
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  rw [hdiff, Finset.card_union_of_disjoint hdisj] at h1
  have hinj1 : Function.Injective (fun u : ℕ => (u, m + 1)) := fun _ _ h => (Prod.mk.inj h).1
  have hinj2 : Function.Injective (fun v : ℕ => (m + 1, v)) := fun _ _ h => (Prod.mk.inj h).2
  rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2] at h1
  have hc := card_coprime_lt (m + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hc
  rw [hc] at h1
  omega

private lemma coprimePairs_card (m : ℕ) (hm : 1 ≤ m) :
    (coprimePairs m).card + 1 = 2 * Phi m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h1 : coprimePairs 1 = {(1, 1)} := by decide
    have h2 : Phi 1 = 1 := by decide
    rw [h1, h2]
    decide
  | succ k hk ih =>
    rw [coprimePairs_card_succ k hk]
    have hphi : Phi (k + 1) = Phi k + Nat.totient (k + 1) := by
      simp only [Phi]
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      ring
    omega

/-- Finite list of all primes `≤ 97`. -/
private def primesLe97 : Finset ℕ :=
  (Finset.Icc 1 97).filter Nat.Prime

private def primesLe97List : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}

private lemma primesLe97_subset : primesLe97 ⊆ primesLe97List := by
  decide

private lemma sum_primesLe97_inv_sq_real :
    ∑ p ∈ primesLe97, (1 : ℝ) / (p : ℝ) ^ 2 < 453 / 1000 := by
  calc ∑ p ∈ primesLe97, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ primesLe97List, (1 : ℝ) / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg primesLe97_subset (fun _ _ _ => by positivity)
    _ < 453 / 1000 := by
        unfold primesLe97List
        norm_num

/-- Telescoping upper bound on `∑_{j=0}^{k-1} 1 / (99 + 2j)^2 < 6 / 1000`. -/
private lemma sum_odd_tail_inv_sq (k : ℕ) :
    ∑ j ∈ Finset.range k, (1 : ℝ) / ((99 + 2 * j : ℕ) : ℝ) ^ 2 < 6 / 1000 := by
  have hstep : ∀ j : ℕ, (1 : ℝ) / ((99 + 2 * j : ℕ) : ℝ) ^ 2 ≤
      (1 / 2 : ℝ) * (1 / ((97 + 2 * j : ℕ) : ℝ) - 1 / ((99 + 2 * j : ℕ) : ℝ)) := by
    intro j
    have ha : (0 : ℝ) < ((97 + 2 * j : ℕ) : ℝ) := by positivity
    have hb : (0 : ℝ) < ((99 + 2 * j : ℕ) : ℝ) := by positivity
    have hab : ((99 + 2 * j : ℕ) : ℝ) = ((97 + 2 * j : ℕ) : ℝ) + 2 := by push_cast; ring
    have hdiff : (1 / 2 : ℝ) * (1 / ((97 + 2 * j : ℕ) : ℝ) - 1 / ((99 + 2 * j : ℕ) : ℝ)) =
        1 / (((97 + 2 * j : ℕ) : ℝ) * ((99 + 2 * j : ℕ) : ℝ)) := by
      field_simp
      linarith only [hab]
    rw [hdiff, sq]
    apply one_div_le_one_div_of_le (mul_pos ha hb)
    nlinarith only [hab, hb]
  have hsum_le : ∑ j ∈ Finset.range k, (1 : ℝ) / ((99 + 2 * j : ℕ) : ℝ) ^ 2 ≤
      (1 / 2 : ℝ) * (1 / 97 - 1 / ((97 + 2 * k : ℕ) : ℝ)) := by
    calc ∑ j ∈ Finset.range k, (1 : ℝ) / ((99 + 2 * j : ℕ) : ℝ) ^ 2
        ≤ ∑ j ∈ Finset.range k,
            (1 / 2 : ℝ) * (1 / ((97 + 2 * j : ℕ) : ℝ) - 1 / ((99 + 2 * j : ℕ) : ℝ)) :=
          Finset.sum_le_sum (fun j _ => hstep j)
      _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.range k,
            (1 / ((97 + 2 * j : ℕ) : ℝ) - 1 / ((97 + 2 * (j + 1) : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          have : 99 + 2 * j = 97 + 2 * (j + 1) := by omega
          rw [this]
      _ = (1 / 2 : ℝ) * (1 / ((97 + 2 * 0 : ℕ) : ℝ) - 1 / ((97 + 2 * k : ℕ) : ℝ)) := by
          congr 1
          exact Finset.sum_range_sub' (fun j => (1 : ℝ) / ((97 + 2 * j : ℕ) : ℝ)) k
      _ = (1 / 2 : ℝ) * (1 / 97 - 1 / ((97 + 2 * k : ℕ) : ℝ)) := by norm_num
  have hpos : (0 : ℝ) < 1 / ((97 + 2 * k : ℕ) : ℝ) := by positivity
  linarith only [hsum_le, hpos]

/-- Explicit upper bound `∑_{p ≤ m, p prime} 1 / p^2 < 459 / 1000`. -/
private lemma sum_primes_inv_sq_lt (m : ℕ) :
    ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 < 459 / 1000 := by
  let P := (Finset.Icc 1 m).filter Nat.Prime
  let P1 := P.filter (· ≤ 97)
  let P2 := P.filter (fun p => ¬ p ≤ 97)
  have hsplit : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 =
      ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 + ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not P (· ≤ 97) _).symm
  have hP1_sub : P1 ⊆ primesLe97 := by
    intro p hp
    simp only [P1, P, primesLe97, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩
  have h1 : ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 < 453 / 1000 := by
    calc ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ p ∈ primesLe97, (1 : ℝ) / (p : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hP1_sub (fun _ _ _ => by positivity)
      _ < 453 / 1000 := sum_primesLe97_inv_sq_real
  have hP2_sub : P2 ⊆ (Finset.range m).image (fun j : ℕ => 99 + 2 * j) := by
    intro p hp
    simp only [P2, P, Finset.mem_filter, Finset.mem_Icc] at hp
    have hgt : 98 ≤ p := by omega
    have hodd : p % 2 = 1 := by
      rcases hp.1.2.eq_two_or_odd with rfl | h
      · omega
      · exact h
    have hge99 : 99 ≤ p := by omega
    refine Finset.mem_image.mpr ⟨(p - 99) / 2, Finset.mem_range.mpr (by omega), by omega⟩
  have hinj : Function.Injective (fun j : ℕ => 99 + 2 * j) := fun a b h => by
    dsimp only at h
    omega
  have h2 : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2 < 6 / 1000 := by
    calc ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ p ∈ (Finset.range m).image (fun j : ℕ => 99 + 2 * j), (1 : ℝ) / (p : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hP2_sub (fun _ _ _ => by positivity)
      _ = ∑ j ∈ Finset.range m, (1 : ℝ) / ((99 + 2 * j : ℕ) : ℝ) ^ 2 :=
          Finset.sum_image (fun a _ b _ h => hinj h)
      _ < 6 / 1000 := sum_odd_tail_inv_sq m
  linarith only [hsplit, h1, h2]

/-- Union bound on non-coprime pairs in `[1, m]^2`. -/
private lemma coprimePairs_card_ge_real (m : ℕ) (hm : 1 ≤ m) :
    (541 / 1000 : ℝ) * (m : ℝ) ^ 2 < (coprimePairs m).card := by
  let S := Finset.Icc 1 m ×ˢ Finset.Icc 1 m
  let bad := S.filter (fun p => ¬ Nat.Coprime p.1 p.2)
  have htot : (coprimePairs m).card + bad.card = m ^ 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => Nat.Coprime p.1 p.2)
    have hS : S.card = m ^ 2 := by simp [S, sq]
    rw [hS] at h
    exact h
  let P := (Finset.Icc 1 m).filter Nat.Prime
  let mult (p : ℕ) : Finset ℕ := (Finset.Icc 1 m).filter (fun x => p ∣ x)
  have hbad_sub : bad ⊆ P.biUnion (fun p => mult p ×ˢ mult p) := by
    intro ⟨u, v⟩ huv
    simp only [bad, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at huv
    have hg : 1 < Nat.gcd u v := by
      have hne1 : Nat.gcd u v ≠ 1 := huv.2
      have hpos : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_left v (by omega)
      omega
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd u v ≠ 1)
    have hpu : p ∣ u := dvd_trans hpdvd (Nat.gcd_dvd_left u v)
    have hpv : p ∣ v := dvd_trans hpdvd (Nat.gcd_dvd_right u v)
    have hple : p ≤ m := le_trans (Nat.le_of_dvd (by omega) hpu) huv.1.1.2
    refine Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩
    · simp only [P, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.one_lt.le, hple⟩, hp⟩
    · simp only [mult, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨huv.1.1, hpu⟩, ⟨huv.1.2, hpv⟩⟩
  have hmult_card : ∀ p : ℕ, 1 ≤ p → (mult p).card ≤ m / p := by
    intro p hp
    have hsub : mult p ⊆ (Finset.Icc 1 (m / p)).image (fun k => p * k) := by
      intro x hx
      simp only [mult, Finset.mem_filter, Finset.mem_Icc] at hx
      obtain ⟨k, rfl⟩ := hx.2
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hk0
        have : k = 0 := by omega
        subst this; omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hx.1.2)
    calc (mult p).card ≤ ((Finset.Icc 1 (m / p)).image (fun k => p * k)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (m / p)).card := Finset.card_image_le
      _ = m / p := by simp
  have hbad_le : bad.card ≤ ∑ p ∈ P, (m / p) ^ 2 := by
    calc bad.card ≤ (P.biUnion (fun p => mult p ×ˢ mult p)).card := Finset.card_le_card hbad_sub
      _ ≤ ∑ p ∈ P, (mult p ×ˢ mult p).card := Finset.card_biUnion_le
      _ = ∑ p ∈ P, (mult p).card ^ 2 := by
          apply Finset.sum_congr rfl; intro p _; simp [sq]
      _ ≤ ∑ p ∈ P, (m / p) ^ 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          exact Nat.pow_le_pow_left (hmult_card p hp1) 2
  have hbad_real : (bad.card : ℝ) ≤ (m : ℝ) ^ 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
    have hcast : (bad.card : ℝ) ≤ ∑ p ∈ P, ((m / p : ℕ) : ℝ) ^ 2 := by exact_mod_cast hbad_le
    calc (bad.card : ℝ) ≤ ∑ p ∈ P, ((m / p : ℕ) : ℝ) ^ 2 := hcast
      _ ≤ ∑ p ∈ P, ((m : ℝ) / (p : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hdiv : ((m / p : ℕ) : ℝ) ≤ (m : ℝ) / (p : ℝ) := Nat.cast_div_le
          have hnn : (0 : ℝ) ≤ ((m / p : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith only [hdiv, hnn]
      _ = (m : ℝ) ^ 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          ring
  have hsum_lt := sum_primes_inv_sq_lt m
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hbad_lt : (bad.card : ℝ) < (459 / 1000 : ℝ) * (m : ℝ) ^ 2 := by
    calc (bad.card : ℝ) ≤ (m : ℝ) ^ 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := hbad_real
      _ < (m : ℝ) ^ 2 * (459 / 1000 : ℝ) := mul_lt_mul_of_pos_left hsum_lt hm_pos
      _ = (459 / 1000 : ℝ) * (m : ℝ) ^ 2 := by ring
  have htot_real : ((coprimePairs m).card : ℝ) + (bad.card : ℝ) = (m : ℝ) ^ 2 := by
    exact_mod_cast htot
  linarith only [htot_real, hbad_lt]

private lemma Phi_ge_quad2_large (m : ℕ) (hm : 24 ≤ m) :
    (m + 1) ^ 2 ≤ 4 * Phi m := by
  have hcp := coprimePairs_card_ge_real m (by omega)
  have hrel : ((coprimePairs m).card : ℝ) + 1 = 2 * (Phi m : ℝ) := by
    exact_mod_cast coprimePairs_card m (by omega)
  have hm_r : (24 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hineq : ((m : ℝ) + 1) ^ 2 < 4 * (Phi m : ℝ) := by
    nlinarith only [hcp, hrel, hm_r]
  have hcast : (((m + 1) ^ 2 : ℕ) : ℝ) < ((4 * Phi m : ℕ) : ℝ) := by
    push_cast; exact hineq
  exact le_of_lt (by exact_mod_cast hcast)

private lemma Phi_ge_quad2_small : ∀ m ∈ Finset.Icc 7 23, (m + 1) ^ 2 ≤ 4 * Phi m := by
  decide

private lemma Phi_ge_quad1_small : ∀ m ∈ Finset.Icc 1 6, m * (m + 1) ≤ 4 * Phi m := by
  decide

/-- Elementary lower bound `m(m + 1) ≤ 4 Φ(m)` for all `m ≥ 1`. -/
theorem Phi_ge_quad1 (m : ℕ) (hm : 1 ≤ m) : m * (m + 1) ≤ 4 * Phi m := by
  by_cases h7 : 7 ≤ m
  · have h2 : (m + 1) ^ 2 ≤ 4 * Phi m := by
      by_cases h24 : 24 ≤ m
      · exact Phi_ge_quad2_large m h24
      · exact Phi_ge_quad2_small m (Finset.mem_Icc.mpr ⟨h7, by omega⟩)
    nlinarith only [h2]
  · exact Phi_ge_quad1_small m (Finset.mem_Icc.mpr ⟨hm, by omega⟩)

/-- Elementary lower bound `(m + 1)^2 ≤ 4 Φ(m)` for all `m ≥ 7`. -/
theorem Phi_ge_quad2 (m : ℕ) (hm : 7 ≤ m) : (m + 1) ^ 2 ≤ 4 * Phi m := by
  by_cases h24 : 24 ≤ m
  · exact Phi_ge_quad2_large m h24
  · exact Phi_ge_quad2_small m (Finset.mem_Icc.mpr ⟨hm, by omega⟩)

/-! ### Step 2: Explicit formula for `S_tot` and `F_tot` on unit intervals `[m, m + 1]` -/

lemma S_tot_eq_on_Icc {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hlo : (m : ℝ) ≤ x) (hhi : x ≤ (m : ℝ) + 1) :
    S_tot x = A_sum m - (Phi m : ℝ) / x := by
  have hx_pos : 0 < x := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith only [this, hlo]
  have hsum_eq : S_tot x = ∑ e ∈ Finset.Icc 1 m, (1 - (e : ℝ) / x) * ((Nat.totient e : ℝ) / (e : ℝ)) := by
    unfold S_tot
    by_cases hxm : x = (m : ℝ)
    · subst hxm
      have hceil : ⌈(m : ℝ)⌉₊ = m := Nat.ceil_natCast m
      rw [hceil]
      have hIcc : Finset.Icc 1 m = insert m (Finset.Ico 1 m) := by
        ext e; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hzero : (1 - (m : ℝ) / (m : ℝ)) * ((Nat.totient m : ℝ) / (m : ℝ)) = 0 := by
        rw [div_self hx_pos.ne']; ring
      linarith only [hzero]
    · have hgt : (m : ℝ) < x := lt_of_le_of_ne hlo (Ne.symm hxm)
      have hceil : ⌈x⌉₊ = m + 1 := by
        apply le_antisymm
        · exact Nat.ceil_le.mpr (by push_cast; exact hhi)
        · have : m < ⌈x⌉₊ := Nat.lt_ceil.mpr hgt
          omega
      have hEq : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
        ext e; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hceil, hEq]
  rw [hsum_eq]
  have hterm : ∀ e ∈ Finset.Icc 1 m,
      (1 - (e : ℝ) / x) * ((Nat.totient e : ℝ) / (e : ℝ)) =
      (Nat.totient e : ℝ) / (e : ℝ) - (Nat.totient e : ℝ) / x := by
    intro e he
    have he_pos : (0 : ℝ) < (e : ℝ) := by
      have := (Finset.mem_Icc.mp he).1; positivity
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [A_sum, Phi, Nat.cast_sum]

lemma S_tot_of_le_one {x : ℝ} (hx : x ≤ 1) : S_tot x = 0 := by
  unfold S_tot
  have hceil : ⌈x⌉₊ ≤ 1 := Nat.ceil_le.mpr (by push_cast; exact hx)
  have hempty : Finset.Ico 1 ⌈x⌉₊ = ∅ := by
    ext e; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
  rw [hempty, Finset.sum_empty]

lemma F_tot_eq_on_Icc {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hlo : (m : ℝ) ≤ x) (hhi : x ≤ (m : ℝ) + 1) :
    F_tot x = A_sum m - (Phi m : ℝ) / x - x / 4 := by
  unfold F_tot
  rw [S_tot_eq_on_Icc hm hlo hhi]

/-- Integer step: `F(m + 1) - F(m) = Φ(m) / (m(m + 1)) - 1/4 ≥ 0` for `m ≥ 1`. -/
lemma F_tot_nat_step (m : ℕ) (hm : 1 ≤ m) : F_tot (m : ℝ) ≤ F_tot ((m : ℝ) + 1) := by
  rw [F_tot_eq_on_Icc hm le_rfl (by linarith),
      F_tot_eq_on_Icc hm (by linarith) le_rfl]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hPhi : ((m : ℝ) * ((m : ℝ) + 1)) ≤ 4 * (Phi m : ℝ) := by
    exact_mod_cast Phi_ge_quad1 m hm
  have hdiff : (A_sum m - (Phi m : ℝ) / ((m : ℝ) + 1) - ((m : ℝ) + 1) / 4) -
      (A_sum m - (Phi m : ℝ) / (m : ℝ) - (m : ℝ) / 4) =
      (4 * (Phi m : ℝ) - (m : ℝ) * ((m : ℝ) + 1)) / (4 * (m : ℝ) * ((m : ℝ) + 1)) := by
    field_simp
    ring
  have hnn : 0 ≤ (4 * (Phi m : ℝ) - (m : ℝ) * ((m : ℝ) + 1)) / (4 * (m : ℝ) * ((m : ℝ) + 1)) :=
    div_nonneg (by linarith only [hPhi]) (by positivity)
  linarith only [hdiff, hnn]

lemma F_tot_nat_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : F_tot (m : ℝ) ≤ F_tot (n : ℝ) := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    calc F_tot (m : ℝ) ≤ F_tot (k : ℝ) := ih
      _ ≤ F_tot ((k : ℝ) + 1) := F_tot_nat_step k (by omega)
      _ = F_tot ((k + 1 : ℕ) : ℝ) := by push_cast; rfl

/-- On each unit interval `[m, m + 1]` (`m ≥ 1`), `F(x) ≥ min (F m) (F (m + 1))` (concavity). -/
lemma F_tot_ge_min_endpoints {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hlo : (m : ℝ) ≤ x) (hhi : x ≤ (m : ℝ) + 1) :
    F_tot (m : ℝ) ≤ F_tot x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hx_pos : (0 : ℝ) < x := by linarith only [hm_pos, hlo]
  have hPhi : (m : ℝ) * ((m : ℝ) + 1) ≤ 4 * (Phi m : ℝ) := by
    exact_mod_cast Phi_ge_quad1 m hm
  rw [F_tot_eq_on_Icc hm le_rfl (by linarith), F_tot_eq_on_Icc hm hlo hhi]
  have hdiff : (A_sum m - (Phi m : ℝ) / x - x / 4) - (A_sum m - (Phi m : ℝ) / (m : ℝ) - (m : ℝ) / 4) =
      (x - (m : ℝ)) * (4 * (Phi m : ℝ) - (m : ℝ) * x) / (4 * (m : ℝ) * x) := by
    field_simp
    ring
  have hnum1 : 0 ≤ x - (m : ℝ) := by linarith only [hlo]
  have hnum2 : 0 ≤ 4 * (Phi m : ℝ) - (m : ℝ) * x := by
    have : (m : ℝ) * x ≤ (m : ℝ) * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left hhi hm_pos.le
    linarith only [hPhi, this]
  have hnn : 0 ≤ (x - (m : ℝ)) * (4 * (Phi m : ℝ) - (m : ℝ) * x) / (4 * (m : ℝ) * x) :=
    div_nonneg (mul_nonneg hnum1 hnum2) (by positivity)
  linarith only [hdiff, hnn]

/-- On `[m, m + 1]` for `m ≥ 7`, `F` is monotonically nondecreasing. -/
lemma F_tot_mono_on_unit {m : ℕ} (hm : 7 ≤ m) {x y : ℝ}
    (hx1 : (m : ℝ) ≤ x) (hxy : x ≤ y) (hy2 : y ≤ (m : ℝ) + 1) :
    F_tot x ≤ F_tot y := by
  have hm1 : 1 ≤ m := by omega
  have hx2 : x ≤ (m : ℝ) + 1 := le_trans hxy hy2
  have hy1 : (m : ℝ) ≤ y := le_trans hx1 hxy
  rw [F_tot_eq_on_Icc hm1 hx1 hx2, F_tot_eq_on_Icc hm1 hy1 hy2]
  have hx_pos : 0 < x := by
    have : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith only [this, hx1]
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  have hPhi : ((m : ℝ) + 1) ^ 2 ≤ 4 * (Phi m : ℝ) := by
    exact_mod_cast Phi_ge_quad2 m hm
  have hdiff : (A_sum m - (Phi m : ℝ) / y - y / 4) - (A_sum m - (Phi m : ℝ) / x - x / 4) =
      (y - x) * (4 * (Phi m : ℝ) - x * y) / (4 * x * y) := by
    field_simp
    ring
  have hxy_le : x * y ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith only [hx2, hy2, hx_pos, hy_pos]
  have hnn : 0 ≤ (y - x) * (4 * (Phi m : ℝ) - x * y) / (4 * x * y) :=
    div_nonneg (mul_nonneg (by linarith only [hxy]) (by linarith only [hPhi, hxy_le]))
      (by positivity)
  linarith only [hdiff, hnn]

/-- `F` is nondecreasing on `[7, ∞)`. -/
lemma F_tot_mono_ge_seven {x y : ℝ} (hx : 7 ≤ x) (hxy : x ≤ y) : F_tot x ≤ F_tot y := by
  set m := ⌊x⌋₊
  set n := ⌊y⌋₊
  have hm7 : 7 ≤ m := Nat.le_floor (by exact_mod_cast hx)
  have hmn : m ≤ n := Nat.floor_mono hxy
  have hx1 : (m : ℝ) ≤ x := Nat.floor_le (by linarith only [hx])
  have hx2 : x ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one x).le
  have hy1 : (n : ℝ) ≤ y := Nat.floor_le (by linarith only [hx, hxy])
  have hy2 : y ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one y).le
  by_cases heq : m = n
  · rw [← heq] at hy2
    exact F_tot_mono_on_unit hm7 hx1 hxy hy2
  · have hlt : m + 1 ≤ n := by omega
    calc F_tot x ≤ F_tot ((m : ℝ) + 1) := F_tot_mono_on_unit hm7 hx1 hx2 le_rfl
      _ = F_tot ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ F_tot (n : ℝ) := F_tot_nat_mono (by omega) hlt
      _ ≤ F_tot y := F_tot_ge_min_endpoints (by omega) hy1 hy2

/-! ### Step 3: Exact finite values for `m = 1, ..., 8` -/

private lemma Phi_1 : Phi 1 = 1 := by decide
private lemma Phi_2 : Phi 2 = 2 := by decide
private lemma Phi_3 : Phi 3 = 4 := by decide
private lemma Phi_4 : Phi 4 = 6 := by decide
private lemma Phi_5 : Phi 5 = 10 := by decide
private lemma Phi_6 : Phi 6 = 12 := by decide
private lemma Phi_7 : Phi 7 = 18 := by decide
private lemma Phi_8 : Phi 8 = 22 := by decide

private lemma A_sum_succ (m : ℕ) :
    A_sum (m + 1) = A_sum m + (Nat.totient (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  simp only [A_sum]
  rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  rw [Finset.sum_insert (by simp)]
  ring

private lemma A_sum_1 : A_sum 1 = 1 := by
  simp [A_sum]
private lemma A_sum_2 : A_sum 2 = 3 / 2 := by
  rw [A_sum_succ, A_sum_1]; norm_num
private lemma A_sum_3 : A_sum 3 = 13 / 6 := by
  rw [A_sum_succ, A_sum_2]; norm_num [show Nat.totient 3 = 2 by decide]
private lemma A_sum_4 : A_sum 4 = 8 / 3 := by
  rw [A_sum_succ, A_sum_3]; norm_num [show Nat.totient 4 = 2 by decide]
private lemma A_sum_5 : A_sum 5 = 52 / 15 := by
  rw [A_sum_succ, A_sum_4]; norm_num [show Nat.totient 5 = 4 by decide]
private lemma A_sum_6 : A_sum 6 = 19 / 5 := by
  rw [A_sum_succ, A_sum_5]; norm_num [show Nat.totient 6 = 2 by decide]
private lemma A_sum_7 : A_sum 7 = 163 / 35 := by
  rw [A_sum_succ, A_sum_6]; norm_num [show Nat.totient 7 = 6 by decide]
private lemma A_sum_8 : A_sum 8 = 361 / 70 := by
  rw [A_sum_succ, A_sum_7]; norm_num [show Nat.totient 8 = 4 by decide]

/-- Shift bound `F(x) ≤ F(x + 1)` for all `x ≥ 1`. -/
lemma F_tot_shift_one {x : ℝ} (hx : 1 ≤ x) : F_tot x ≤ F_tot (x + 1) := by
  by_cases h7 : 7 ≤ x
  · exact F_tot_mono_ge_seven h7 (by linarith)
  · set m := ⌊x⌋₊
    have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hx)
    have hm6 : m ≤ 6 := by
      have : x < 7 := lt_of_not_ge h7
      have := Nat.floor_le (by linarith only [hx] : 0 ≤ x)
      have : (m : ℝ) < 7 := lt_of_le_of_lt this ‹x < 7›
      have : m < 7 := by exact_mod_cast this
      omega
    have hx1 : (m : ℝ) ≤ x := Nat.floor_le (by linarith only [hx])
    have hx2 : x ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    have hxp1_lo : ((m + 1 : ℕ) : ℝ) ≤ x + 1 := by push_cast; linarith only [hx1]
    have hxp1_hi : x + 1 ≤ ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith only [hx2]
    rw [F_tot_eq_on_Icc hm1 hx1 hx2, F_tot_eq_on_Icc (by omega) hxp1_lo hxp1_hi]
    have hx_pos : 0 < x := by linarith only [hx]
    have hxp_pos : 0 < x + 1 := by linarith only [hx]
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases hm_cases with hm | hm | hm | hm | hm | hm
    · rw [hm, A_sum_1, A_sum_2, Phi_1, Phi_2]; push_cast
      have hdiff : (3 / 2 - 2 / (x + 1) - (x + 1) / 4) - (1 - 1 / x - x / 4) =
          (x ^ 2 - 3 * x + 4) / (4 * x * (x + 1)) := by field_simp; ring
      have hnn : 0 ≤ (x ^ 2 - 3 * x + 4) / (4 * x * (x + 1)) :=
        div_nonneg (by nlinarith only [sq_nonneg (2 * x - 3)]) (by positivity)
      linarith only [hdiff, hnn]
    · rw [hm, A_sum_2, A_sum_3, Phi_2, Phi_3]; push_cast
      have hdiff : (13 / 6 - 4 / (x + 1) - (x + 1) / 4) - (3 / 2 - 2 / x - x / 4) =
          (5 * x ^ 2 - 19 * x + 24) / (12 * x * (x + 1)) := by field_simp; ring
      have hnn : 0 ≤ (5 * x ^ 2 - 19 * x + 24) / (12 * x * (x + 1)) :=
        div_nonneg (by nlinarith only [sq_nonneg (10 * x - 19)]) (by positivity)
      linarith only [hdiff, hnn]
    · rw [hm, A_sum_3, A_sum_4, Phi_3, Phi_4]; push_cast
      have hdiff : (8 / 3 - 6 / (x + 1) - (x + 1) / 4) - (13 / 6 - 4 / x - x / 4) =
          (x ^ 2 - 7 * x + 16) / (4 * x * (x + 1)) := by field_simp; ring
      have hnn : 0 ≤ (x ^ 2 - 7 * x + 16) / (4 * x * (x + 1)) :=
        div_nonneg (by nlinarith only [sq_nonneg (2 * x - 7)]) (by positivity)
      linarith only [hdiff, hnn]
    · rw [hm, A_sum_4, A_sum_5, Phi_4, Phi_5]; push_cast
      have hdiff : (52 / 15 - 10 / (x + 1) - (x + 1) / 4) - (8 / 3 - 6 / x - x / 4) =
          (11 * x ^ 2 - 69 * x + 120) / (20 * x * (x + 1)) := by field_simp; ring
      have hnn : 0 ≤ (11 * x ^ 2 - 69 * x + 120) / (20 * x * (x + 1)) :=
        div_nonneg (by nlinarith only [sq_nonneg (22 * x - 69)]) (by positivity)
      linarith only [hdiff, hnn]
    · rw [hm] at hx1 hx2 ⊢
      rw [A_sum_5, A_sum_6, Phi_5, Phi_6]; push_cast at hx1 hx2 ⊢
      have hdiff : (19 / 5 - 12 / (x + 1) - (x + 1) / 4) - (52 / 15 - 10 / x - x / 4) =
          ((x - 15) * (x - 8)) / (12 * x * (x + 1)) := by field_simp; ring
      have hnn : 0 ≤ ((x - 15) * (x - 8)) / (12 * x * (x + 1)) :=
        div_nonneg (by nlinarith only [hx1, hx2]) (by positivity)
      linarith only [hdiff, hnn]
    · rw [hm, A_sum_6, A_sum_7, Phi_6, Phi_7]; push_cast
      have hdiff : (163 / 35 - 18 / (x + 1) - (x + 1) / 4) - (19 / 5 - 12 / x - x / 4) =
          (17 * x ^ 2 - 151 * x + 336) / (28 * x * (x + 1)) := by field_simp; ring
      have hnn : 0 ≤ (17 * x ^ 2 - 151 * x + 336) / (28 * x * (x + 1)) :=
        div_nonneg (by nlinarith only [sq_nonneg (34 * x - 151)]) (by positivity)
      linarith only [hdiff, hnn]

/-- Unit-interval maximum bound: for every `m : ℕ` and `x ∈ [m, m + 1]`, `F(x) ≤ F(m + 2)`. -/
lemma F_tot_le_add_two {m : ℕ} {x : ℝ} (hlo : (m : ℝ) ≤ x) (hhi : x ≤ (m : ℝ) + 1) :
    F_tot x ≤ F_tot ((m + 2 : ℕ) : ℝ) := by
  by_cases h7 : 7 ≤ m
  · have hle : x ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith only [hhi]
    have hx7 : 7 ≤ x := by
      have : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h7
      linarith only [this, hlo]
    exact F_tot_mono_ge_seven hx7 hle
  · have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- m = 0: x ∈ [0, 1], F(x) = -x/4 ≤ 0 = F(2)
      have hx1 : x ≤ 1 := by simpa using hhi
      have hFx : F_tot x = -x / 4 := by unfold F_tot; rw [S_tot_of_le_one hx1]; ring
      have hF2 : F_tot ((2 : ℕ) : ℝ) = 0 := by
        rw [F_tot_eq_on_Icc (m := 2) (by omega) le_rfl (by norm_num), A_sum_2, Phi_2]
        norm_num
      rw [hFx, hF2]
      have hx0 : 0 ≤ x := by simpa using hlo
      linarith only [hx0]
    · -- m = 1: x ∈ [1, 2], F(x) ≤ F(2) ≤ F(3)
      have hx_pos : 0 < x := by push_cast at hlo; linarith only [hlo]
      have hF2 : F_tot x ≤ F_tot ((2 : ℕ) : ℝ) := by
        rw [F_tot_eq_on_Icc (m := 1) le_rfl hlo hhi,
            F_tot_eq_on_Icc (m := 1) le_rfl (by norm_num) (by norm_num), A_sum_1, Phi_1]
        push_cast at hlo hhi ⊢
        have hdiff : (1 - 1 / 2 - 2 / 4) - (1 - 1 / x - x / 4) = (2 - x) ^ 2 / (4 * x) := by
          field_simp; ring
        have hnn : 0 ≤ (2 - x) ^ 2 / (4 * x) := div_nonneg (sq_nonneg _) (by positivity)
        linarith only [hdiff, hnn]
      exact le_trans hF2 (F_tot_nat_mono (by omega) (by omega))
    · -- m = 2: x ∈ [2, 3], F(x) ≤ F(4) = 1/6
      have hx_pos : 0 < x := by push_cast at hlo; linarith only [hlo]
      rw [F_tot_eq_on_Icc (m := 2) (by omega) hlo hhi,
          F_tot_eq_on_Icc (m := 4) (by omega) le_rfl (by norm_num),
          A_sum_2, Phi_2, A_sum_4, Phi_4]
      push_cast
      have hdiff : (8 / 3 - 6 / 4 - 4 / 4) - (3 / 2 - 2 / x - x / 4) =
          (3 * x ^ 2 - 16 * x + 24) / (12 * x) := by field_simp; ring
      have hnn : 0 ≤ (3 * x ^ 2 - 16 * x + 24) / (12 * x) :=
        div_nonneg (by nlinarith only [sq_nonneg (3 * x - 8)]) (by positivity)
      linarith only [hdiff, hnn]
    · -- m = 3: x ∈ [3, 4], F(x) ≤ F(4) ≤ F(5)
      have hx_pos : 0 < x := by push_cast at hlo; linarith only [hlo]
      have hF4 : F_tot x ≤ F_tot ((4 : ℕ) : ℝ) := by
        rw [F_tot_eq_on_Icc (m := 3) (by omega) hlo hhi,
            F_tot_eq_on_Icc (m := 3) (by omega) (by norm_num) (by norm_num), A_sum_3, Phi_3]
        push_cast at hlo hhi ⊢
        have hdiff : (13 / 6 - 4 / 4 - 4 / 4) - (13 / 6 - 4 / x - x / 4) =
            (4 - x) ^ 2 / (4 * x) := by field_simp; ring
        have hnn : 0 ≤ (4 - x) ^ 2 / (4 * x) := div_nonneg (sq_nonneg _) (by positivity)
        linarith only [hdiff, hnn]
      exact le_trans hF4 (F_tot_nat_mono (by omega) (by omega))
    · -- m = 4: x ∈ [4, 5], F(x) ≤ F(6) = 3/10
      have hx_pos : 0 < x := by push_cast at hlo; linarith only [hlo]
      rw [F_tot_eq_on_Icc (m := 4) (by omega) hlo hhi,
          F_tot_eq_on_Icc (m := 6) (by omega) le_rfl (by norm_num),
          A_sum_4, Phi_4, A_sum_6, Phi_6]
      push_cast
      have hdiff : (19 / 5 - 12 / 6 - 6 / 4) - (8 / 3 - 6 / x - x / 4) =
          (15 * x ^ 2 - 142 * x + 360) / (60 * x) := by field_simp; ring
      have hnn : 0 ≤ (15 * x ^ 2 - 142 * x + 360) / (60 * x) :=
        div_nonneg (by nlinarith only [sq_nonneg (15 * x - 71)]) (by positivity)
      linarith only [hdiff, hnn]
    · -- m = 5: x ∈ [5, 6], F(x) ≤ F(6) ≤ F(7)
      have hx_pos : 0 < x := by push_cast at hlo; linarith only [hlo]
      have hF6 : F_tot x ≤ F_tot ((6 : ℕ) : ℝ) := by
        rw [F_tot_eq_on_Icc (m := 5) (by omega) hlo hhi,
            F_tot_eq_on_Icc (m := 5) (by omega) (by norm_num) (by norm_num), A_sum_5, Phi_5]
        push_cast at hlo hhi ⊢
        have hdiff : (52 / 15 - 10 / 6 - 6 / 4) - (52 / 15 - 10 / x - x / 4) =
            (6 - x) * (40 - 6 * x) / (24 * x) := by field_simp; ring
        have hnn : 0 ≤ (6 - x) * (40 - 6 * x) / (24 * x) :=
          div_nonneg (mul_nonneg (by linarith only [hhi]) (by linarith only [hhi])) (by positivity)
        linarith only [hdiff, hnn]
      exact le_trans hF6 (F_tot_nat_mono (by omega) (by omega))
    · -- m = 6: x ∈ [6, 7], F(x) ≤ F(8) = 57/140
      have hx_pos : 0 < x := by push_cast at hlo; linarith only [hlo]
      rw [F_tot_eq_on_Icc (m := 6) (by omega) hlo hhi,
          F_tot_eq_on_Icc (m := 8) (by omega) le_rfl (by norm_num),
          A_sum_6, Phi_6, A_sum_8, Phi_8]
      push_cast
      have hdiff : (361 / 70 - 22 / 8 - 8 / 4) - (19 / 5 - 12 / x - x / 4) =
          (7 * x ^ 2 - 95 * x + 336) / (28 * x) := by field_simp; ring
      have hnn : 0 ≤ (7 * x ^ 2 - 95 * x + 336) / (28 * x) :=
        div_nonneg (by nlinarith only [sq_nonneg (14 * x - 95)]) (by positivity)
      linarith only [hdiff, hnn]

/-! ### Step 4: Main Totient Increment Theorems -/

/-- If `x ≥ 0` and `y ≥ 2`, then `S(x + y) - S(x) ≥ y / 4`. -/
theorem S_increment_ge_two {x y : ℝ} (hx : 0 ≤ x) (hy : 2 ≤ y) :
    y / 4 ≤ S_tot (x + y) - S_tot x := by
  suffices hF : F_tot x ≤ F_tot (x + y) by
    unfold F_tot at hF
    linarith only [hF]
  set m := ⌊x⌋₊
  have hx1 : (m : ℝ) ≤ x := Nat.floor_le hx
  have hx2 : x ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one x).le
  set z := x + y
  have hz_ge : ((m + 2 : ℕ) : ℝ) ≤ z := by push_cast; linarith only [hx1, hy]
  set k := ⌊z⌋₊
  have hk_ge : m + 2 ≤ k := Nat.le_floor hz_ge
  have hz1 : (k : ℝ) ≤ z := Nat.floor_le (by linarith only [hx, hy])
  have hz2 : z ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one z).le
  calc F_tot x ≤ F_tot ((m + 2 : ℕ) : ℝ) := F_tot_le_add_two hx1 hx2
    _ ≤ F_tot (k : ℝ) := F_tot_nat_mono (by omega) hk_ge
    _ ≤ F_tot z := F_tot_ge_min_endpoints (by omega) hz1 hz2

/-- If `x ≥ 1` and `y ≥ 1`, then `S(x + y) - S(x) ≥ y / 4`. -/
theorem S_increment_ge {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    y / 4 ≤ S_tot (x + y) - S_tot x := by
  by_cases hy2 : 2 ≤ y
  · exact S_increment_ge_two (by linarith only [hx]) hy2
  · suffices hF : F_tot x ≤ F_tot (x + y) by
      unfold F_tot at hF
      linarith only [hF]
    set z := x + y
    have hxz1 : x + 1 ≤ z := by linarith only [hy]
    by_cases h7 : 7 ≤ x + 1
    · exact le_trans (F_tot_shift_one hx) (F_tot_mono_ge_seven h7 hxz1)
    · -- x + 1 < 7 and x + 1 ≤ z < x + 2; check whether ⌊x + 1⌋ = ⌊z⌋ or ⌊z⌋ = ⌊x + 1⌋ + 1
      set m := ⌊x⌋₊
      have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hx)
      have hx1 : (m : ℝ) ≤ x := Nat.floor_le (by linarith only [hx])
      have hx2 : x ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one x).le
      by_cases hcmp : z ≤ (m : ℝ) + 2
      · -- Both `x + 1` and `z` lie in `[m + 1, m + 2]`, and `F(x) ≤ F(x+1)` & `F(m+1) ≤ F(z)`:
        -- In fact `F` is concave on `[m + 1, m + 2]`, so `F(z) ≥ min(F(x+1), F(m+2))`!
        -- Wait: `F(m+2) ≥ F(m+1)`, and we check `F(x) ≤ F(m+2)`?
        -- Even simpler: since `m ≤ x ≤ m + 1` and `x + 1 ≤ z ≤ m + 2`,
        -- `F(z) ≥ min(F(x + 1), F(m + 2))` by concavity on `[m + 1, m + 2]`!
        have hconc : min (F_tot (x + 1)) (F_tot ((m + 2 : ℕ) : ℝ)) ≤ F_tot z := by
          have h1 : ((m + 1 : ℕ) : ℝ) ≤ x + 1 := by push_cast; linarith only [hx1]
          have h2 : x + 1 ≤ ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith only [hx2]
          have h3 : ((m + 1 : ℕ) : ℝ) ≤ z := by push_cast; linarith only [hx1, hy]
          have h4 : z ≤ ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith only [hcmp]
          have h5 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
          have h6 : ((m + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
          rw [F_tot_eq_on_Icc (by omega) h1 h2, F_tot_eq_on_Icc (by omega) h5 h6,
              F_tot_eq_on_Icc (by omega) h3 h4]
          have hxp_pos : 0 < x + 1 := by linarith only [hx]
          have hz_pos : 0 < z := by linarith only [hx, hy]
          have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
          have hgap : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) - (x + 1) := by push_cast; linarith only [hx2]
          by_cases hzero : ((m + 2 : ℕ) : ℝ) = x + 1
          · have hzx : z = x + 1 := by
              push_cast at hzero
              linarith only [hxz1, hcmp, hzero]
            rw [hzx]
            exact min_le_left _ _
          · have hgap_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) - (x + 1) := lt_of_le_of_ne hgap (Ne.symm (sub_ne_zero.mpr hzero))
            let t : ℝ := (z - (x + 1)) / (((m + 2 : ℕ) : ℝ) - (x + 1))
            have ht0 : 0 ≤ t := div_nonneg (by linarith only [hxz1]) hgap_pos.le
            have ht1 : t ≤ 1 := (div_le_one hgap_pos).mpr (by push_cast; linarith only [hcmp])
            have hconv : (1 - t) * (A_sum (m + 1) - (Phi (m + 1) : ℝ) / (x + 1) - (x + 1) / 4) +
                t * (A_sum (m + 1) - (Phi (m + 1) : ℝ) / ((m + 2 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) / 4) ≤
                A_sum (m + 1) - (Phi (m + 1) : ℝ) / z - z / 4 := by
              have hzt : z = (1 - t) * (x + 1) + t * ((m + 2 : ℕ) : ℝ) := by
                dsimp only [t]; field_simp; ring
              have hinv : 1 / z ≤ (1 - t) / (x + 1) + t / ((m + 2 : ℕ) : ℝ) := by
                have hdiff : ((1 - t) / (x + 1) + t / ((m + 2 : ℕ) : ℝ)) - 1 / z =
                    t * (1 - t) * (((m + 2 : ℕ) : ℝ) - (x + 1)) ^ 2 /
                      (z * (x + 1) * ((m + 2 : ℕ) : ℝ)) := by
                  have hne : (1 - t) * (x + 1) + t * ((m + 2 : ℕ) : ℝ) ≠ 0 := hzt ▸ hz_pos.ne'
                  rw [hzt]; field_simp [hne]; ring
                have hnn : 0 ≤ t * (1 - t) * (((m + 2 : ℕ) : ℝ) - (x + 1)) ^ 2 /
                    (z * (x + 1) * ((m + 2 : ℕ) : ℝ)) :=
                  div_nonneg (mul_nonneg (mul_nonneg ht0 (by linarith only [ht1])) (sq_nonneg _))
                    (by positivity)
                linarith only [hdiff, hnn]
              have hPhi_nn : (0 : ℝ) ≤ (Phi (m + 1) : ℝ) := Nat.cast_nonneg _
              have hmul : (Phi (m + 1) : ℝ) / z ≤
                  (1 - t) * ((Phi (m + 1) : ℝ) / (x + 1)) +
                  t * ((Phi (m + 1) : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
                have h := mul_le_mul_of_nonneg_left hinv hPhi_nn
                have hL : (Phi (m + 1) : ℝ) * (1 / z) = (Phi (m + 1) : ℝ) / z := by ring
                have hR : (Phi (m + 1) : ℝ) * ((1 - t) / (x + 1) + t / ((m + 2 : ℕ) : ℝ)) =
                    (1 - t) * ((Phi (m + 1) : ℝ) / (x + 1)) +
                    t * ((Phi (m + 1) : ℝ) / ((m + 2 : ℕ) : ℝ)) := by ring
                linarith only [h, hL, hR]
              nlinarith only [hzt, hmul]
            have hmin : min (A_sum (m + 1) - (Phi (m + 1) : ℝ) / (x + 1) - (x + 1) / 4)
                (A_sum (m + 1) - (Phi (m + 1) : ℝ) / ((m + 2 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) / 4) ≤
                (1 - t) * (A_sum (m + 1) - (Phi (m + 1) : ℝ) / (x + 1) - (x + 1) / 4) +
                t * (A_sum (m + 1) - (Phi (m + 1) : ℝ) / ((m + 2 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) / 4) := by
              nlinarith only [min_le_left (A_sum (m + 1) - (Phi (m + 1) : ℝ) / (x + 1) - (x + 1) / 4)
                (A_sum (m + 1) - (Phi (m + 1) : ℝ) / ((m + 2 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) / 4),
                min_le_right (A_sum (m + 1) - (Phi (m + 1) : ℝ) / (x + 1) - (x + 1) / 4)
                (A_sum (m + 1) - (Phi (m + 1) : ℝ) / ((m + 2 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) / 4),
                ht0, ht1]
            exact le_trans hmin hconv
        exact le_trans (le_min (F_tot_shift_one hx) (F_tot_le_add_two hx1 hx2)) hconc
      · -- z > m + 2 and z < m + 3 (since y < 2 and x ≤ m + 1)
        have hz_lo : ((m + 2 : ℕ) : ℝ) ≤ z := by push_cast; linarith only [hcmp]
        have hz_hi : z ≤ ((m + 2 : ℕ) : ℝ) + 1 := by push_cast; linarith only [hx2, hy2]
        calc F_tot x ≤ F_tot ((m + 2 : ℕ) : ℝ) := F_tot_le_add_two hx1 hx2
          _ ≤ F_tot z := F_tot_ge_min_endpoints (by omega) hz_lo hz_hi

/-- For every `x ≥ 2`, `S(x) ≥ x / 4`. -/
theorem S_ge_quarter {x : ℝ} (hx : 2 ≤ x) : x / 4 ≤ S_tot x := by
  have h := S_increment_ge_two (x := 0) (y := x) le_rfl hx
  rw [zero_add, S_tot_of_le_one (x := 0) (by norm_num), sub_zero] at h
  exact h

end JSP000837
