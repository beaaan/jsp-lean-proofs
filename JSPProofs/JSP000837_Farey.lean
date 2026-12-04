import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic

/-!
# Farey Sequence Counting, Primitive Progressions, and Gap Lemmas for JSP-000837 (Erdős #1005)

This module proves the elementary Farey and sieve lemmas used in the proof of
Erdős Problem #1005 (`JSP-000837`):

1. `fareyFinset`, `fareyVal`, `fareyCountIn`: finite representation of the Farey
   sequence `F_n` of order `n` as reduced pairs `(p, q)` with `0 ≤ p ≤ q ≤ n`, `1 ≤ q`.
2. `harmonic_le_log_add_one` and `sum_divisors_card_le`: elementary harmonic and
   divisor-sum bounds `H_M ≤ log M + 1` and `∑_{e ≤ M} τ(e) ≤ M (log M + 1)`.
3. `primitive_progression_count_Icc`, `primitive_progression_count_gt`,
   `primitive_progression_count_Ioo`: Möbius-inversion count of integers `q` in an
   interval satisfying `q ≡ r [MOD s]` and `Nat.Coprime q e` (when `Nat.Coprime e s`).
4. `uniform_farey_count_lower`: uniform lower bound
   `#(F_n ∩ (α, β)) ≥ (1/8) (β - α) n^2 - 2 n (log n + 1)` via Möbius inversion
   and telescoping `∑_{d=1}^n μ(d)/d^2 ≥ 1/4`.
5. `farey_gap` and `exists_enclosing_farey_gap`: Bézout proof that consecutive
   fractions `h/s < h'/s'` in `F_Q` satisfy `h' * s = h * s' + 1` and `Q < s + s'`.
-/

namespace JSP000837

open scoped BigOperators ArithmeticFunction.Moebius
open ArithmeticFunction

/-! ### Section 1: Farey Sequence Definitions -/

/-- The Farey sequence of order `n` represented as reduced pairs `(p, q)` with
`0 ≤ p ≤ q ≤ n` and `1 ≤ q`. -/
def fareyFinset (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 0 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2)

/-- The rational value `p / q` of a pair `(p, q)`. -/
def fareyVal (p : ℕ × ℕ) : ℚ :=
  (p.1 : ℚ) / (p.2 : ℚ)

lemma mem_fareyFinset {n : ℕ} {p : ℕ × ℕ} :
    p ∈ fareyFinset n ↔ 1 ≤ p.2 ∧ p.2 ≤ n ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2 := by
  simp only [fareyFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨_, _⟩, ⟨hq1, hq2⟩⟩, hle, hcop⟩
    exact ⟨hq1, hq2, hle, hcop⟩
  · rintro ⟨hq1, hq2, hle, hcop⟩
    exact ⟨⟨⟨Nat.zero_le _, le_trans hle hq2⟩, ⟨hq1, hq2⟩⟩, hle, hcop⟩

lemma zero_one_mem_fareyFinset {n : ℕ} (hn : 1 ≤ n) : (0, 1) ∈ fareyFinset n := by
  rw [mem_fareyFinset]
  exact ⟨le_rfl, hn, Nat.zero_le 1, (Nat.coprime_zero_left 1).mpr rfl⟩

lemma one_one_mem_fareyFinset {n : ℕ} (hn : 1 ≤ n) : (1, 1) ∈ fareyFinset n := by
  rw [mem_fareyFinset]
  exact ⟨le_rfl, hn, le_rfl, Nat.coprime_one_left 1⟩

lemma fareyVal_nonneg (p : ℕ × ℕ) : (0 : ℚ) ≤ fareyVal p := by
  unfold fareyVal
  positivity

lemma fareyVal_le_one {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ fareyFinset n) : fareyVal p ≤ 1 := by
  rw [mem_fareyFinset] at hp
  unfold fareyVal
  have hq : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast (by omega : 0 < p.2)
  rw [div_le_one hq]
  exact_mod_cast hp.2.2.1

/-- Distinct pairs in `fareyFinset n` have distinct rational values. -/
lemma fareyVal_injOn (n : ℕ) : Set.InjOn fareyVal (fareyFinset n : Set (ℕ × ℕ)) := by
  intro p hp q hq hEq
  rw [Finset.mem_coe, mem_fareyFinset] at hp hq
  unfold fareyVal at hEq
  have hp2 : (p.2 : ℚ) ≠ 0 := by exact_mod_cast (by omega : p.2 ≠ 0)
  have hq2 : (q.2 : ℚ) ≠ 0 := by exact_mod_cast (by omega : q.2 ≠ 0)
  rw [div_eq_div_iff hp2 hq2] at hEq
  have hnat : p.1 * q.2 = q.1 * p.2 := by exact_mod_cast hEq
  have hd1 : p.2 ∣ q.2 := by
    have : p.2 ∣ p.1 * q.2 := ⟨q.1, by linarith only [hnat]⟩
    exact hp.2.2.2.symm.dvd_of_dvd_mul_left this
  have hd2 : q.2 ∣ p.2 := by
    have : q.2 ∣ q.1 * p.2 := ⟨p.1, by linarith only [hnat]⟩
    exact hq.2.2.2.symm.dvd_of_dvd_mul_left this
  have h2 : p.2 = q.2 := Nat.dvd_antisymm hd1 hd2
  have h1 : p.1 = q.1 := by
    rw [h2] at hnat
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q.2) hnat
  exact Prod.ext h1 h2

/-- Number of Farey fractions of order `n` strictly inside `(α, β)`. -/
def fareyCountIn (n : ℕ) (α β : ℚ) : ℕ :=
  ((fareyFinset n).filter (fun p => α < fareyVal p ∧ fareyVal p < β)).card

lemma fareyCountIn_mono_interval {n : ℕ} {α α' β β' : ℚ} (hα : α' ≤ α) (hβ : β ≤ β') :
    fareyCountIn n α β ≤ fareyCountIn n α' β' := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, lt_of_le_of_lt hα hp.2.1, lt_of_lt_of_le hp.2.2 hβ⟩

/-! ### Section 2: Harmonic, Divisor, and Möbius Identities -/

/-- Elementary harmonic sum bound `∑_{d=1}^M 1/d ≤ log M + 1`. -/
lemma harmonic_le_log_add_one (M : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp [Real.log_one]
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith only [hlog, hsub]
    linarith only [ih, hstep]

/-- Elementary divisor-sum bound `∑_{e=1}^M τ(e) ≤ M (log M + 1)`. -/
lemma sum_divisors_card_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ e ∈ Finset.Icc 1 M, (e.divisors.card : ℝ) ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) := by
  have hnat : ∑ e ∈ Finset.Icc 1 M, e.divisors.card =
      ∑ d ∈ Finset.Icc 1 M, ((Finset.Icc 1 M).filter (fun e => d ∣ e)).card := by
    have h1 : ∀ e ∈ Finset.Icc 1 M,
        e.divisors.card = ∑ d ∈ Finset.Icc 1 M, (if d ∣ e then 1 else 0) := by
      intro e he
      rw [Finset.mem_Icc] at he
      rw [← Finset.card_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd, he0⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
        have hd2 : d ≤ M := le_trans (Nat.le_of_dvd (by omega) hd) he.2
        exact ⟨⟨hd1, hd2⟩, hd⟩
      · rintro ⟨_, hd⟩
        exact ⟨hd, by omega⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_filter]
  have hmult : ∀ d ∈ Finset.Icc 1 M,
      ((Finset.Icc 1 M).filter (fun e => d ∣ e)).card ≤ M / d := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hsub : (Finset.Icc 1 M).filter (fun e => d ∣ e) ⊆
        (Finset.Icc 1 (M / d)).image (fun k => d * k) := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_Icc] at he
      rcases he.2 with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this; simp at he
      have hk2 : k ≤ M / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by linarith [he.1.2])
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, rfl⟩
    calc ((Finset.Icc 1 M).filter (fun e => d ∣ e)).card
        ≤ ((Finset.Icc 1 (M / d)).image (fun k => d * k)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (M / d)).card := Finset.card_image_le
      _ = M / d := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (M / d) 1
  calc ∑ e ∈ Finset.Icc 1 M, (e.divisors.card : ℝ)
      = ((∑ e ∈ Finset.Icc 1 M, e.divisors.card : ℕ) : ℝ) := by push_cast; rfl
    _ = ((∑ d ∈ Finset.Icc 1 M, ((Finset.Icc 1 M).filter (fun e => d ∣ e)).card : ℕ) : ℝ) := by
          rw [hnat]
    _ = ∑ d ∈ Finset.Icc 1 M, (((Finset.Icc 1 M).filter (fun e => d ∣ e)).card : ℝ) := by
          push_cast; rfl
    _ ≤ ∑ d ∈ Finset.Icc 1 M, ((M / d : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          exact_mod_cast hmult d hd
    _ ≤ ∑ d ∈ Finset.Icc 1 M, (M : ℝ) / (d : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := by
            have := (Finset.mem_Icc.mp hd).1; positivity
          rw [le_div_iff₀ hd_pos]
          exact_mod_cast Nat.div_mul_le_self M d
    _ = (M : ℝ) * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_le_log_add_one M hM) (Nat.cast_nonneg M)

/-- Fundamental Möbius divisor sum: `∑_{d ∣ n} μ(d) = 1` if `n = 1` and `0` otherwise. -/
lemma sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) n
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

/-- Coprime indicator via Möbius sum over divisors of `e`. -/
lemma sum_moebius_dvd_eq_coprime (q e : ℕ) (he : 1 ≤ e) :
    ∑ d ∈ e.divisors, (if d ∣ q then (μ d : ℤ) else 0) = if Nat.Coprime q e then 1 else 0 := by
  have hsub : e.divisors.filter (fun d => d ∣ q) = (Nat.gcd q e).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    have hg0 : Nat.gcd q e ≠ 0 := by
      intro h
      have := (Nat.gcd_eq_zero_iff.mp h).2
      omega
    constructor
    · rintro ⟨⟨hde, _⟩, hdq⟩
      exact ⟨Nat.dvd_gcd hdq hde, hg0⟩
    · rintro ⟨hdg, _⟩
      exact ⟨⟨dvd_trans hdg (Nat.gcd_dvd_right q e), by omega⟩,
        dvd_trans hdg (Nat.gcd_dvd_left q e)⟩
  rw [← Finset.sum_filter, hsub]
  exact sum_moebius_divisors (Nat.gcd q e)

/-- Möbius formula `∑_{d ∣ e} μ(d) / d = φ(e) / e`. -/
lemma sum_moebius_div_eq_totient_div (e : ℕ) (he : 1 ≤ e) :
    ∑ d ∈ e.divisors, ((μ d : ℤ) : ℝ) / (d : ℝ) = (Nat.totient e : ℝ) / (e : ℝ) := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun n => (Nat.totient n : ℝ)) (g := fun n => (n : ℝ))).mp
    (fun n _ => by exact_mod_cast Nat.sum_totient n) e (by omega)
  have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
  rw [eq_div_iff he_pos.ne', Finset.sum_mul]
  rw [← hinv]
  rw [Nat.sum_divisorsAntidiagonal (fun d k => ((μ d : ℤ) : ℝ) * (k : ℝ))]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ e := Nat.dvd_of_mem_divisors hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have := Nat.pos_of_mem_divisors hd; positivity
  have hmul : (d : ℝ) * ((e / d : ℕ) : ℝ) = (e : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hd_dvd
  field_simp [hd_pos.ne']
  rw [← hmul]
  ring

/-! ### Section 3: Primitive Arithmetic Progression Counting (Cipollini Lemma 1) -/

/-- Count of integers in `[1, X]` congruent to `r [MOD M]` is within `1` of `X / M`. -/
lemma card_modEq_Icc_approx (X M r : ℕ) (hM : 1 ≤ M) :
    |(((Finset.Icc 1 X).filter (fun q => q ≡ r [MOD M])).card : ℝ) - (X : ℝ) / (M : ℝ)| ≤ 1 := by
  set u := r % M
  have hu : u < M := Nat.mod_lt r (by omega)
  have hfilt : (Finset.Icc 1 X).filter (fun q => q ≡ r [MOD M]) =
      (Finset.Icc 1 X).filter (fun q => q % M = u) := rfl
  rw [hfilt]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  by_cases hu0 : u = 0
  · rw [hu0]
    have hcard : ((Finset.Icc 1 X).filter (fun q => q % M = 0)).card = X / M := by
      have hEq : (Finset.Icc 1 X).filter (fun q => q % M = 0) =
          (Finset.Icc 1 (X / M)).image (fun k => M * k) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hq1, hq2⟩, hmod⟩
          have hdvd : M ∣ q := Nat.dvd_of_mod_eq_zero hmod
          rcases hdvd with ⟨k, rfl⟩
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have : k = 0 := by omega
            subst this; omega
          have hk2 : k ≤ X / M := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
          exact ⟨k, ⟨hk1, hk2⟩, rfl⟩
        · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
          refine ⟨⟨by nlinarith, ?_⟩, Nat.mul_mod_right M k⟩
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le (by omega)).mp hk2
      rw [hEq, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
      rw [Nat.card_Icc]; exact Nat.add_sub_cancel (X / M) 1
    rw [hcard, abs_le]
    have hle : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]; exact_mod_cast Nat.div_mul_le_self X M
    have hlt : (X : ℝ) / (M : ℝ) < ((X / M : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hM_pos]
      have h1 : X < (X / M + 1) * M := by
        have := Nat.div_add_mod X M
        have := Nat.mod_lt X (by omega : 0 < M)
        nlinarith
      exact_mod_cast h1
    constructor <;> linarith
  · have hu1 : 1 ≤ u := by omega
    have hcard : ((Finset.Icc 1 X).filter (fun q => q % M = u)).card = (X + M - u) / M := by
      have hEq : (Finset.Icc 1 X).filter (fun q => q % M = u) =
          (Finset.range ((X + M - u) / M)).image (fun k => u + k * M) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, hq2⟩, hmod⟩
          refine ⟨q / M, ?_, ?_⟩
          · rw [Nat.lt_div_iff_mul_lt (by omega)]
            have := Nat.div_add_mod q M
            have hmul : q / M * M = M * (q / M) := Nat.mul_comm _ _
            omega
          · have := Nat.div_add_mod q M
            linarith
        · rintro ⟨k, hk, rfl⟩
          have hk' : (k + 1) * M ≤ X + M - u := by
            have hle : k + 1 ≤ (X + M - u) / M := by omega
            exact (Nat.le_div_iff_mul_le (by omega)).mp hle
          have hk'' : k * M + M ≤ X + M - u := by linarith only [hk']
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
      rw [hEq, Finset.card_image_of_injective _ (fun a b h => by
        have : a * M = b * M := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega) this)]
      rw [Finset.card_range]
    rw [hcard, abs_le]
    set K := (X + M - u) / M
    have h1 : K * M ≤ X + M - u := Nat.div_mul_le_self (X + M - u) M
    have h2 : X + M - u < (K + 1) * M := by
      have hdm := Nat.div_add_mod (X + M - u) M
      have hml := Nat.mod_lt (X + M - u) (by omega : 0 < M)
      have hK : M * K = K * M := Nat.mul_comm M K
      dsimp only [K] at hK ⊢
      linarith
    have h1r : (K : ℝ) * (M : ℝ) ≤ (X : ℝ) + (M : ℝ) := by
      have : K * M ≤ X + M := by omega
      exact_mod_cast this
    have h2r : (X : ℝ) ≤ (K : ℝ) * (M : ℝ) + (M : ℝ) := by
      have : X ≤ (K + 1) * M := by omega
      have hcast : (X : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (M : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have h1d : (K : ℝ) - (X : ℝ) / (M : ℝ) ≤ 1 := by
      have hle : (K : ℝ) - 1 ≤ (X : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hM_pos]; nlinarith
      linarith
    have h2d : -(1 : ℝ) ≤ (K : ℝ) - (X : ℝ) / (M : ℝ) := by
      have hle : (X : ℝ) / (M : ℝ) ≤ (K : ℝ) + 1 := by
        rw [div_le_iff₀ hM_pos]; nlinarith
      linarith
    exact ⟨h2d, h1d⟩

/-- Count of integers `q ∈ [1, X]` with `q ≡ r [MOD s]` and `Nat.Coprime q e`. -/
def primProgCount (X s r e : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun q => q ≡ r [MOD s] ∧ Nat.Coprime q e)).card

/-- Cipollini Lemma 1 (initial segment `[1, X]`):
when `Nat.Coprime e s`, `|primProgCount X s r e - (X / s) * (φ(e) / e)| ≤ τ(e)`. -/
lemma primitive_progression_count_Icc {X s r e : ℕ} (hs : 1 ≤ s) (he : 1 ≤ e)
    (hcop : Nat.Coprime e s) :
    |(primProgCount X s r e : ℝ) - ((X : ℝ) / (s : ℝ)) * ((Nat.totient e : ℝ) / (e : ℝ))| ≤
      (e.divisors.card : ℝ) := by
  have hmob : (primProgCount X s r e : ℤ) =
      ∑ d ∈ e.divisors, (μ d : ℤ) *
        (((Finset.Icc 1 X).filter (fun q => q ≡ r [MOD s] ∧ d ∣ q)).card : ℤ) := by
    unfold primProgCount
    have h1 : (((Finset.Icc 1 X).filter (fun q => q ≡ r [MOD s] ∧ Nat.Coprime q e)).card : ℤ) =
        ∑ q ∈ (Finset.Icc 1 X).filter (fun q => q ≡ r [MOD s]),
          (if Nat.Coprime q e then (1 : ℤ) else 0) := by
      rw [← Finset.sum_filter]
      simp only [Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    have h2 : ∀ q ∈ (Finset.Icc 1 X).filter (fun q => q ≡ r [MOD s]),
        (if Nat.Coprime q e then (1 : ℤ) else 0) =
          ∑ d ∈ e.divisors, (if d ∣ q then (μ d : ℤ) else 0) :=
      fun q _ => (sum_moebius_dvd_eq_coprime q e he).symm
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmobR : (primProgCount X s r e : ℝ) =
      ∑ d ∈ e.divisors, ((μ d : ℤ) : ℝ) *
        (((Finset.Icc 1 X).filter (fun q => q ≡ r [MOD s] ∧ d ∣ q)).card : ℝ) := by
    exact_mod_cast hmob
  rw [hmobR, ← sum_moebius_div_eq_totient_div e he, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ d ∈ e.divisors, (((μ d : ℤ) : ℝ) *
          (((Finset.Icc 1 X).filter (fun q => q ≡ r [MOD s] ∧ d ∣ q)).card : ℝ) -
          (X : ℝ) / (s : ℝ) * (((μ d : ℤ) : ℝ) / (d : ℝ)))|
      ≤ ∑ d ∈ e.divisors, |((μ d : ℤ) : ℝ) *
          (((Finset.Icc 1 X).filter (fun q => q ≡ r [MOD s] ∧ d ∣ q)).card : ℝ) -
          (X : ℝ) / (s : ℝ) * (((μ d : ℤ) : ℝ) / (d : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ e.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_dvd : d ∣ e := Nat.dvd_of_mem_divisors hd
        have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
        have hdcop : Nat.Coprime d s := hcop.coprime_dvd_left hd_dvd
        -- By CRT, there is a unique residue class mod (d * s) solving q ≡ 0 [MOD d] ∧ q ≡ r [MOD s]
        obtain ⟨u, hu_d, hu_s⟩ := Nat.chineseRemainder hdcop 0 r
        have hfilt : (Finset.Icc 1 X).filter (fun q => q ≡ r [MOD s] ∧ d ∣ q) =
            (Finset.Icc 1 X).filter (fun q => q ≡ u [MOD d * s]) := by
          ext q
          simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          rw [← Nat.modEq_and_modEq_iff_modEq_mul hdcop]
          constructor
          · rintro ⟨hqs, hqd⟩
            have hq0 : q ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr hqd
            exact ⟨hq0.trans hu_d.symm, hqs.trans hu_s.symm⟩
          · rintro ⟨hqd, hqs⟩
            exact ⟨hqs.trans hu_s, Nat.modEq_zero_iff_dvd.mp (hqd.trans hu_d)⟩
        rw [hfilt]
        have hfactor : ((μ d : ℤ) : ℝ) *
            (((Finset.Icc 1 X).filter (fun q => q ≡ u [MOD d * s])).card : ℝ) -
            (X : ℝ) / (s : ℝ) * (((μ d : ℤ) : ℝ) / (d : ℝ)) =
            ((μ d : ℤ) : ℝ) *
            ((((Finset.Icc 1 X).filter (fun q => q ≡ u [MOD d * s])).card : ℝ) -
              (X : ℝ) / ((d * s : ℕ) : ℝ)) := by
          push_cast; ring
        rw [hfactor, abs_mul]
        have hmu : |((μ d : ℤ) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        have herr := card_modEq_Icc_approx X (d * s) u (by nlinarith)
        calc |((μ d : ℤ) : ℝ)| *
              |(((Finset.Icc 1 X).filter (fun q => q ≡ u [MOD d * s])).card : ℝ) -
                (X : ℝ) / ((d * s : ℕ) : ℝ)|
            ≤ 1 * 1 := mul_le_mul hmu herr (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = (e.divisors.card : ℝ) := by simp

/-- Lower bound on primitive progression count in `(A, B]`. -/
lemma primitive_progression_count_Ioc {A B s r e : ℕ} (hAB : A ≤ B)
    (hs : 1 ≤ s) (he : 1 ≤ e) (hcop : Nat.Coprime e s) :
    (((B : ℝ) - (A : ℝ)) / (s : ℝ)) * ((Nat.totient e : ℝ) / (e : ℝ)) - 2 * (e.divisors.card : ℝ) ≤
      (((Finset.Ioc A B).filter (fun q => q ≡ r [MOD s] ∧ Nat.Coprime q e)).card : ℝ) := by
  have hsub : (Finset.Icc 1 A).filter (fun q => q ≡ r [MOD s] ∧ Nat.Coprime q e) ⊆
      (Finset.Icc 1 B).filter (fun q => q ≡ r [MOD s] ∧ Nat.Coprime q e) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
    exact ⟨⟨hq.1.1, le_trans hq.1.2 hAB⟩, hq.2⟩
  have hsdiff : (Finset.Icc 1 B).filter (fun q => q ≡ r [MOD s] ∧ Nat.Coprime q e) \
      (Finset.Icc 1 A).filter (fun q => q ≡ r [MOD s] ∧ Nat.Coprime q e) =
      (Finset.Ioc A B).filter (fun q => q ≡ r [MOD s] ∧ Nat.Coprime q e) := by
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
  have hcard_add : ((Finset.Ioc A B).filter (fun q => q ≡ r [MOD s] ∧ Nat.Coprime q e)).card +
      primProgCount A s r e = primProgCount B s r e := by
    rw [← hsdiff]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hcardR : (((Finset.Ioc A B).filter (fun q => q ≡ r [MOD s] ∧ Nat.Coprime q e)).card : ℝ) =
      (primProgCount B s r e : ℝ) - (primProgCount A s r e : ℝ) := by
    have hcast : (((Finset.Ioc A B).filter (fun q => q ≡ r [MOD s] ∧ Nat.Coprime q e)).card : ℝ) +
        (primProgCount A s r e : ℝ) = (primProgCount B s r e : ℝ) := by exact_mod_cast hcard_add
    linarith only [hcast]
  rw [hcardR]
  have hB := (abs_le.mp (primitive_progression_count_Icc (X := B) (r := r) hs he hcop)).1
  have hA := (abs_le.mp (primitive_progression_count_Icc (X := A) (r := r) hs he hcop)).2
  have hlin : ((B : ℝ) - (A : ℝ)) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) =
      (B : ℝ) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) -
      (A : ℝ) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by ring
  linarith only [hB, hA, hlin]

/-- Lower bound on primitive progression count in `(L, n] ∩ [1, n]`. -/
lemma primitive_progression_count_gt {n s r e : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hs : 1 ≤ s) (he : 1 ≤ e) (hcop : Nat.Coprime e s) :
    (max ((n : ℝ) - L) 0 / (s : ℝ)) * ((Nat.totient e : ℝ) / (e : ℝ)) - 2 * (e.divisors.card : ℝ) ≤
      (((Finset.Icc 1 n).filter (fun q : ℕ => L < (q : ℝ) ∧ q ≡ r [MOD s] ∧ Nat.Coprime q e)).card : ℝ) := by
  by_cases hLn : (n : ℝ) ≤ L
  · have hmax : max ((n : ℝ) - L) 0 = 0 := max_eq_right (by linarith only [hLn])
    rw [hmax, zero_div, zero_mul, zero_sub]
    have h1 : (0 : ℝ) ≤ (e.divisors.card : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (((Finset.Icc 1 n).filter
        (fun q : ℕ => L < (q : ℝ) ∧ q ≡ r [MOD s] ∧ Nat.Coprime q e)).card : ℝ) := Nat.cast_nonneg _
    linarith only [h1, h2]
  · push Not at hLn
    have hmax : max ((n : ℝ) - L) 0 = (n : ℝ) - L := max_eq_left (by linarith only [hLn])
    rw [hmax]
    set A := ⌊L⌋₊
    have hAn : A ≤ n := le_of_lt ((Nat.floor_lt hL).mpr hLn)
    have hAL : (A : ℝ) ≤ L := Nat.floor_le hL
    have hfilt : (Finset.Ioc A n).filter (fun q => q ≡ r [MOD s] ∧ Nat.Coprime q e) =
        (Finset.Icc 1 n).filter (fun q : ℕ => L < (q : ℝ) ∧ q ≡ r [MOD s] ∧ Nat.Coprime q e) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
      have hiff : A < q ↔ L < (q : ℝ) := Nat.floor_lt hL
      constructor
      · rintro ⟨⟨hAq, hqn⟩, hprop⟩
        exact ⟨⟨by omega, hqn⟩, hiff.mp hAq, hprop⟩
      · rintro ⟨⟨_, hqn⟩, hLq, hprop⟩
        exact ⟨⟨hiff.mpr hLq, hqn⟩, hprop⟩
    rw [← hfilt]
    have hstep := primitive_progression_count_Ioc hAn hs he hcop (r := r)
    have hmono : ((n : ℝ) - L) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) ≤
        ((n : ℝ) - (A : ℝ)) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply div_le_div_of_nonneg_right (by linarith only [hAL]) (by positivity)
    linarith only [hstep, hmono]

/-- Lower bound on primitive progression count in `(L, U) ∩ [1, n]`. -/
lemma primitive_progression_count_Ioo {n s r e : ℕ} {L U : ℝ} (hL : 0 ≤ L)
    (hs : 1 ≤ s) (he : 1 ≤ e) (hcop : Nat.Coprime e s) :
    (max (min (n : ℝ) U - L) 0 / (s : ℝ)) * ((Nat.totient e : ℝ) / (e : ℝ)) -
      ((1 : ℝ) / (s : ℝ)) - 2 * (e.divisors.card : ℝ) ≤
      (((Finset.Icc 1 n).filter
        (fun q : ℕ => L < (q : ℝ) ∧ (q : ℝ) < U ∧ q ≡ r [MOD s] ∧ Nat.Coprime q e)).card : ℝ) := by
  by_cases hpos : min (n : ℝ) U - L ≤ 1
  · have hmax : max (min (n : ℝ) U - L) 0 ≤ 1 := max_le hpos zero_le_one
    have hphi : (Nat.totient e : ℝ) / (e : ℝ) ≤ 1 := by
      have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
      rw [div_le_one he_pos]
      exact_mod_cast Nat.totient_le e
    have hterm : max (min (n : ℝ) U - L) 0 / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) ≤
        (1 : ℝ) / (s : ℝ) := by
      calc max (min (n : ℝ) U - L) 0 / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ))
          ≤ max (min (n : ℝ) U - L) 0 / (s : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hphi (by positivity)
        _ = max (min (n : ℝ) U - L) 0 / (s : ℝ) := mul_one _
        _ ≤ 1 / (s : ℝ) := div_le_div_of_nonneg_right hmax (by positivity)
    have h1 : (0 : ℝ) ≤ (e.divisors.card : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (((Finset.Icc 1 n).filter
        (fun q : ℕ => L < (q : ℝ) ∧ (q : ℝ) < U ∧ q ≡ r [MOD s] ∧ Nat.Coprime q e)).card : ℝ) :=
      Nat.cast_nonneg _
    linarith only [hterm, h1, h2]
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
    have hfilt : (Finset.Ioc A B).filter (fun q => q ≡ r [MOD s] ∧ Nat.Coprime q e) =
        (Finset.Icc 1 n).filter
          (fun q : ℕ => L < (q : ℝ) ∧ (q : ℝ) < U ∧ q ≡ r [MOD s] ∧ Nat.Coprime q e) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
      have hiffL : A < q ↔ L < (q : ℝ) := Nat.floor_lt hL
      have hiffU : q ≤ ⌈U⌉₊ - 1 ↔ (q : ℝ) < U := by
        rw [← Nat.lt_ceil]
        omega
      constructor
      · rintro ⟨⟨hAq, hqB⟩, hprop⟩
        have hqn : q ≤ n := le_trans hqB (Nat.min_le_left _ _)
        have hqU : q ≤ ⌈U⌉₊ - 1 := le_trans hqB (Nat.min_le_right _ _)
        exact ⟨⟨by omega, hqn⟩, hiffL.mp hAq, hiffU.mp hqU, hprop⟩
      · rintro ⟨⟨_, hqn⟩, hLq, hqU, hprop⟩
        exact ⟨⟨hiffL.mpr hLq, le_min hqn (hiffU.mpr hqU)⟩, hprop⟩
    rw [← hfilt]
    have hstep := primitive_progression_count_Ioc hAB hs he hcop (r := r)
    have hphi : (Nat.totient e : ℝ) / (e : ℝ) ≤ 1 := by
      have he_pos : (0 : ℝ) < (e : ℝ) := by positivity
      rw [div_le_one he_pos]
      exact_mod_cast Nat.totient_le e
    have hlen : (min (n : ℝ) U - L) - 1 ≤ (B : ℝ) - (A : ℝ) := by linarith only [hAL, hBU]
    have hmain : (min (n : ℝ) U - L) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) - 1 / (s : ℝ) ≤
        ((B : ℝ) - (A : ℝ)) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by
      have h1 : ((min (n : ℝ) U - L) - 1) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) ≤
          ((B : ℝ) - (A : ℝ)) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_right hlen (by positivity)
      have h2 : (1 : ℝ) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) ≤ 1 / (s : ℝ) := by
        calc (1 : ℝ) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ))
            ≤ (1 : ℝ) / (s : ℝ) * 1 := mul_le_mul_of_nonneg_left hphi (by positivity)
          _ = 1 / (s : ℝ) := mul_one _
      have h3 : ((min (n : ℝ) U - L) - 1) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) =
          (min (n : ℝ) U - L) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) -
          1 / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by ring
      linarith only [h1, h2, h3]
    linarith only [hstep, hmain]

/-! ### Section 4: Uniform Farey Count Lower Bound (Cipollini Lemma 2, Elementary Form) -/

/-- Number of integers strictly between `x` and `y` is within `1` of `y - x`. -/
private lemma card_int_open_interval_approx (n : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ (n : ℝ)) :
    |(((Finset.Icc 1 n).filter (fun m : ℕ => x < (m : ℝ) ∧ (m : ℝ) < y)).card : ℝ) - (y - x)| ≤ 1 := by
  by_cases hy0 : y ≤ 0
  · have hxy0 : x = 0 ∧ y = 0 := ⟨by linarith, by linarith⟩
    have hempty : (Finset.Icc 1 n).filter (fun m : ℕ => x < (m : ℝ) ∧ (m : ℝ) < y) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hm1, _⟩, _, hmy⟩
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    rw [hempty, Finset.card_empty, Nat.cast_zero, hxy0.1, hxy0.2]
    norm_num
  · push Not at hy0
    have hceil1 : 1 ≤ ⌈y⌉₊ := by
      have : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr hy0
      omega
    have hceil_le : ⌈y⌉₊ ≤ n := Nat.ceil_le.mpr hy
    have hEq : (Finset.Icc 1 n).filter (fun m : ℕ => x < (m : ℝ) ∧ (m : ℝ) < y) =
        Finset.Ioc ⌊x⌋₊ (⌈y⌉₊ - 1) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      have h1 : ⌊x⌋₊ < m ↔ x < (m : ℝ) := Nat.floor_lt hx
      have h2 : m ≤ ⌈y⌉₊ - 1 ↔ (m : ℝ) < y := by
        rw [← Nat.lt_ceil]
        omega
      constructor
      · rintro ⟨_, hxm, hmy⟩
        exact ⟨h1.mpr hxm, h2.mpr hmy⟩
      · rintro ⟨hlo, hhi⟩
        exact ⟨⟨by omega, by omega⟩, h1.mp hlo, h2.mp hhi⟩
    rw [hEq, Nat.card_Ioc]
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    have hfl_gt : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
    have hcl_ge : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
    have hcl_lt : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0.le
    have hcast_c : ((⌈y⌉₊ - 1 : ℕ) : ℝ) = (⌈y⌉₊ : ℝ) - 1 := by simpa using Nat.cast_sub hceil1
    by_cases hcmp : ⌊x⌋₊ ≤ ⌈y⌉₊ - 1
    · have hsub : ((⌈y⌉₊ - 1 - ⌊x⌋₊ : ℕ) : ℝ) = (⌈y⌉₊ : ℝ) - 1 - (⌊x⌋₊ : ℝ) := by
        rw [Nat.cast_sub hcmp, hcast_c]
      rw [hsub, abs_le]
      constructor <;> linarith
    · have hzero : ⌈y⌉₊ - 1 - ⌊x⌋₊ = 0 := by omega
      have hge : (⌈y⌉₊ : ℝ) - 1 < (⌊x⌋₊ : ℝ) := by
        have : ⌈y⌉₊ - 1 < ⌊x⌋₊ := by omega
        have hlt : ((⌈y⌉₊ - 1 : ℕ) : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast this
        rw [hcast_c] at hlt
        exact hlt
      rw [hzero, Nat.cast_zero, abs_le]
      constructor <;> linarith

/-- Elementary telescoping lower bound `∑_{d=1}^n μ(d)/d^2 ≥ 1/4` for `n ≥ 1`. -/
private lemma sum_moebius_div_sq_ge (n : ℕ) (hn : 1 ≤ n) :
    (1 / 4 : ℝ) ≤ ∑ d ∈ Finset.Icc 1 n, ((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2 := by
  by_cases hn1 : n = 1
  · subst hn1; simp; norm_num
  · by_cases hn2 : n = 2
    · subst hn2
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      rw [ArithmeticFunction.moebius_apply_one,
          ArithmeticFunction.moebius_apply_prime Nat.prime_two]
      norm_num
    · have hn3 : 3 ≤ n := by omega
      have hsplit : Finset.Icc 1 n = insert 1 (insert 2 (Finset.Icc 3 n)) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      rw [ArithmeticFunction.moebius_apply_one,
          ArithmeticFunction.moebius_apply_prime Nat.prime_two]
      have htail : ∑ d ∈ Finset.Icc 3 n, ((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2 ≥ -(1 / 2 : ℝ) := by
        have h1 : ∀ d ∈ Finset.Icc 3 n,
            -((1 : ℝ) / ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / (d : ℝ)) ≤
              ((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2 := by
          intro d hd
          rw [Finset.mem_Icc] at hd
          have hmu : -(1 : ℝ) ≤ ((μ d : ℤ) : ℝ) := by
            have := (abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := d))).1
            exact_mod_cast this
          have hd_pos : (0 : ℝ) < (d : ℝ) := by
            have : 1 ≤ d := by omega
            positivity
          have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
            have : 1 ≤ d - 1 := by omega
            positivity
          have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            simpa using Nat.cast_sub (by omega : 1 ≤ d)
          have hfrac : (1 : ℝ) / (d : ℝ) ^ 2 ≤ (1 : ℝ) / ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / (d : ℝ) := by
            rw [hcast]
            have hdiff : ((1 : ℝ) / ((d : ℝ) - 1) - 1 / (d : ℝ)) - 1 / (d : ℝ) ^ 2 =
                1 / ((d : ℝ) ^ 2 * ((d : ℝ) - 1)) := by
              have hne : (d : ℝ) - 1 ≠ 0 := by linarith [hcast, hd1_pos]
              field_simp [hd_pos.ne', hne]; ring
            have hnn : 0 ≤ 1 / ((d : ℝ) ^ 2 * ((d : ℝ) - 1)) := by
              have : 0 < (d : ℝ) - 1 := by linarith [hcast, hd1_pos]
              positivity
            linarith only [hdiff, hnn]
          have hdiv : -(1 : ℝ) / (d : ℝ) ^ 2 ≤ ((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hmu (sq_nonneg _)
          have hneg : -((1 : ℝ) / (d : ℝ) ^ 2) = -(1 : ℝ) / (d : ℝ) ^ 2 := by ring
          linarith only [hfrac, hdiv, hneg]
        have hsum_le : ∀ m : ℕ, 3 ≤ m → ∑ d ∈ Finset.Icc 3 m,
            ((1 : ℝ) / ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / (d : ℝ)) =
            (1 : ℝ) / 2 - (1 : ℝ) / (m : ℝ) := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            have hIcc : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
              ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih]
            simp only [Nat.add_sub_cancel]
            ring
        have hge : -(∑ d ∈ Finset.Icc 3 n,
            ((1 : ℝ) / ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / (d : ℝ))) ≤
            ∑ d ∈ Finset.Icc 3 n, ((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2 := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum h1
        rw [hsum_le n hn3] at hge
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hinv_nn : (0 : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by positivity
        linarith only [hge, hinv_nn]
      norm_num at *
      linarith only [htail]

/-- Uniform elementary Farey count lower bound (Cipollini Lemma 2, without `ζ(2)`):
for `n ≥ 1` and `0 ≤ α ≤ β ≤ 1`,
`#(F_n ∩ (α, β)) ≥ (1/8) (β - α) n^2 - 2 n (log n + 1)`. -/
theorem uniform_farey_count_lower {n : ℕ} (hn : 1 ≤ n) {α β : ℚ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    (1 / 8 : ℝ) * ((β : ℝ) - (α : ℝ)) * (n : ℝ) ^ 2 -
      2 * (n : ℝ) * (Real.log (n : ℝ) + 1) ≤ (fareyCountIn n α β : ℝ) := by
  let c : ℕ → ℕ := fun k =>
    ((Finset.Icc 1 k).filter (fun m : ℕ => (α : ℝ) * (k : ℝ) < (m : ℝ) ∧ (m : ℝ) < (β : ℝ) * (k : ℝ))).card
  -- Step 1: Express fareyCountIn via Möbius inversion over d ∈ [1, n]
  have hmob : (fareyCountIn n α β : ℤ) =
      ∑ d ∈ Finset.Icc 1 n, (μ d : ℤ) * (∑ k ∈ Finset.Icc 1 (n / d), (c k : ℤ)) := by
    have hsplit_img : fareyCountIn n α β =
        ∑ q ∈ Finset.Icc 1 n,
          (((Finset.Icc 1 q).filter (fun p : ℕ =>
            (α : ℝ) * (q : ℝ) < (p : ℝ) ∧ (p : ℝ) < (β : ℝ) * (q : ℝ) ∧ Nat.Coprime p q)).image
            (fun p => (p, q))).card := by
      unfold fareyCountIn
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨p, q⟩
        simp only [Finset.mem_filter, mem_fareyFinset, Finset.mem_biUnion, Finset.mem_Icc,
          Finset.mem_image]
        constructor
        · rintro ⟨⟨hq1, hq2, hpq, hcop⟩, hlo, hhi⟩
          have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
          have hlo' : α * (q : ℚ) < (p : ℚ) := by
            unfold fareyVal at hlo; exact (lt_div_iff₀ hq_pos).mp hlo
          have hhi' : (p : ℚ) < β * (q : ℚ) := by
            unfold fareyVal at hhi; exact (div_lt_iff₀ hq_pos).mp hhi
          have hp1 : 1 ≤ p := by
            by_contra hp0
            have : p = 0 := by omega
            subst this
            have : (0 : ℚ) ≤ α * (q : ℚ) := mul_nonneg hα hq_pos.le
            simp only [Nat.cast_zero] at hlo'
            linarith
          have hloR : (α : ℝ) * (q : ℝ) < (p : ℝ) := by exact_mod_cast hlo'
          have hhiR : (p : ℝ) < (β : ℝ) * (q : ℝ) := by exact_mod_cast hhi'
          exact ⟨q, ⟨hq1, hq2⟩, p, ⟨⟨hp1, hpq⟩, hloR, hhiR, hcop⟩, rfl⟩
        · rintro ⟨q', ⟨hq1, hq2⟩, p', ⟨⟨hp1, hpq⟩, hloR, hhiR, hcop⟩, hEq⟩
          cases hEq
          have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
          have hloQ : α * (q : ℚ) < (p : ℚ) := by exact_mod_cast hloR
          have hhiQ : (p : ℚ) < β * (q : ℚ) := by exact_mod_cast hhiR
          refine ⟨⟨hq1, hq2, hpq, hcop⟩, ?_, ?_⟩
          · unfold fareyVal; exact (lt_div_iff₀ hq_pos).mpr hloQ
          · unfold fareyVal; exact (div_lt_iff₀ hq_pos).mpr hhiQ
      · intro q1 _ q2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).2.symm
    have hsplit : fareyCountIn n α β =
        ∑ q ∈ Finset.Icc 1 n,
          ((Finset.Icc 1 q).filter (fun p : ℕ =>
            (α : ℝ) * (q : ℝ) < (p : ℝ) ∧ (p : ℝ) < (β : ℝ) * (q : ℝ) ∧ Nat.Coprime p q)).card := by
      rw [hsplit_img]
      refine Finset.sum_congr rfl fun q _ => ?_
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
    -- Rewrite via Möbius inversion on each q
    have hq_mob : ∀ q ∈ Finset.Icc 1 n,
        (((Finset.Icc 1 q).filter (fun p : ℕ =>
          (α : ℝ) * (q : ℝ) < (p : ℝ) ∧ (p : ℝ) < (β : ℝ) * (q : ℝ) ∧ Nat.Coprime p q)).card : ℤ) =
        ∑ d ∈ Finset.Icc 1 n, if d ∣ q then (μ d : ℤ) * (c (q / d) : ℤ) else 0 := by
      intro q hq
      rw [Finset.mem_Icc] at hq
      let S := (Finset.Icc 1 q).filter
        (fun p : ℕ => (α : ℝ) * (q : ℝ) < (p : ℝ) ∧ (p : ℝ) < (β : ℝ) * (q : ℝ))
      have h1 : (((Finset.Icc 1 q).filter (fun p : ℕ =>
          (α : ℝ) * (q : ℝ) < (p : ℝ) ∧ (p : ℝ) < (β : ℝ) * (q : ℝ) ∧ Nat.Coprime p q)).card : ℤ) =
          ∑ p ∈ S, (if Nat.Coprime p q then (1 : ℤ) else 0) := by
        rw [← Finset.sum_filter]
        simp only [S, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext p; simp [and_assoc]
      rw [h1]
      have h2 : ∀ p ∈ S, (if Nat.Coprime p q then (1 : ℤ) else 0) =
          ∑ d ∈ q.divisors, (if d ∣ p then (μ d : ℤ) else 0) :=
        fun p _ => (sum_moebius_dvd_eq_coprime p q hq.1).symm
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      have hdiv_eq : q.divisors = (Finset.Icc 1 n).filter (fun d => d ∣ q) := by
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hd, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
            le_trans (Nat.le_of_dvd (by omega) hd) hq.2⟩, hd⟩
        · rintro ⟨_, hd⟩
          exact ⟨hd, by omega⟩
      rw [hdiv_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with hdq
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 2
        -- Bijection between {p ∈ S | d ∣ p} and {m ∈ [1, q/d] | α(q/d) < m < β(q/d)}
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdq (by omega)
        have hdR : (0 : ℝ) < (d : ℝ) := by positivity
        have hqeq : ((q : ℕ) : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdq).symm
        have hbij : S.filter (fun p => d ∣ p) =
            ((Finset.Icc 1 (q / d)).filter (fun m : ℕ =>
              (α : ℝ) * ((q / d : ℕ) : ℝ) < (m : ℝ) ∧
              (m : ℝ) < (β : ℝ) * ((q / d : ℕ) : ℝ))).image (fun m => d * m) := by
          ext p
          simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨⟨⟨hp1, hpq⟩, hlo, hhi⟩, ⟨m, rfl⟩⟩
            have hm1 : 1 ≤ m := by
              by_contra hm0
              have : m = 0 := by omega
              subst this; omega
            have hmq : m ≤ q / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
            refine ⟨m, ⟨⟨hm1, hmq⟩, ?_, ?_⟩, rfl⟩
            · rw [hqeq, Nat.cast_mul] at hlo
              nlinarith
            · rw [hqeq, Nat.cast_mul] at hhi
              nlinarith
          · rintro ⟨m, ⟨⟨hm1, hmq⟩, hlo, hhi⟩, rfl⟩
            refine ⟨⟨⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hmq⟩, ?_, ?_⟩, ⟨m, rfl⟩⟩
            · rw [hqeq, Nat.cast_mul]; nlinarith
            · rw [hqeq, Nat.cast_mul]; nlinarith
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hd_pos h)]
      · rfl
    rw [hsplit, Nat.cast_sum]
    rw [Finset.sum_congr rfl hq_mob, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hbij : (Finset.Icc 1 n).filter (fun q => d ∣ q) =
        (Finset.Icc 1 (n / d)).image (fun k => d * k) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hq1, hqn⟩, ⟨k, rfl⟩⟩
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this
          simp at hq1
        exact ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩, rfl⟩
      · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
        refine ⟨⟨by nlinarith, ?_⟩, ⟨k, rfl⟩⟩
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (by omega)).mp hkn
    rw [hbij, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.mul_div_cancel_left k (by omega)]
  -- Step 2: Estimate inner sum ∑_{k=1}^{n/d} c(k) within 2 n / d of ((β - α)/2) * (n/d)^2
  have hmobR : (fareyCountIn n α β : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, ((μ d : ℤ) : ℝ) * (∑ k ∈ Finset.Icc 1 (n / d), (c k : ℝ)) := by
    exact_mod_cast hmob
  have hαR : (0 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hαβR : (α : ℝ) ≤ (β : ℝ) := by exact_mod_cast hαβ
  have hβR : (β : ℝ) ≤ 1 := by exact_mod_cast hβ
  have hinner : ∀ d ∈ Finset.Icc 1 n,
      |(∑ k ∈ Finset.Icc 1 (n / d), (c k : ℝ)) -
        ((β : ℝ) - (α : ℝ)) / 2 * ((n : ℝ) / (d : ℝ)) ^ 2| ≤ 2 * (n : ℝ) / (d : ℝ) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    set M := n / d
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have : 1 ≤ d := hd.1; positivity
    have hM_le : (M : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self n d
    have hM_gt : (n : ℝ) / (d : ℝ) - 1 < (M : ℝ) := by
      have h1 : n < (M + 1) * d := by
        have hdm := Nat.div_add_mod n d
        have hml := Nat.mod_lt n (by omega : 0 < d)
        have hMcomm : d * M = M * d := Nat.mul_comm d M
        dsimp only [M] at hMcomm ⊢
        linarith
      have h1r : (n : ℝ) < ((M : ℝ) + 1) * (d : ℝ) := by exact_mod_cast h1
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]
      linarith
    have hc_approx : ∀ k ∈ Finset.Icc 1 M,
        |(c k : ℝ) - ((β : ℝ) - (α : ℝ)) * (k : ℝ)| ≤ 1 := by
      intro k hk
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h := card_int_open_interval_approx k (x := (α : ℝ) * (k : ℝ)) (y := (β : ℝ) * (k : ℝ))
        (mul_nonneg hαR hk0) (mul_le_mul_of_nonneg_right hαβR hk0)
        (by nlinarith)
      have hsub : (β : ℝ) * (k : ℝ) - (α : ℝ) * (k : ℝ) = ((β : ℝ) - (α : ℝ)) * (k : ℝ) := by ring
      rw [hsub] at h
      exact h
    have hsum_k : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
      have hnat : 2 * ∑ k ∈ Finset.Icc 1 M, k = M * (M + 1) := by
        induction M with
        | zero => simp
        | succ m ih =>
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          linarith
      have hcast : ((2 * ∑ k ∈ Finset.Icc 1 M, k : ℕ) : ℝ) = ((M * (M + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      linarith
    have hstep1 : |(∑ k ∈ Finset.Icc 1 M, (c k : ℝ)) -
        ((β : ℝ) - (α : ℝ)) * ((M : ℝ) * ((M : ℝ) + 1) / 2)| ≤ (M : ℝ) := by
      rw [← hsum_k, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ k ∈ Finset.Icc 1 M, ((c k : ℝ) - ((β : ℝ) - (α : ℝ)) * (k : ℝ))|
          ≤ ∑ k ∈ Finset.Icc 1 M, |(c k : ℝ) - ((β : ℝ) - (α : ℝ)) * (k : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_le_sum hc_approx
        _ = (M : ℝ) := by simp
    have hstep2 : |(M : ℝ) * ((M : ℝ) + 1) / 2 - ((n : ℝ) / (d : ℝ)) ^ 2 / 2| ≤ (n : ℝ) / (d : ℝ) := by
      rw [abs_le]
      have hnd_nn : (0 : ℝ) ≤ (n : ℝ) / (d : ℝ) := by positivity
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      constructor <;> nlinarith
    have htri : |(∑ k ∈ Finset.Icc 1 M, (c k : ℝ)) -
        ((β : ℝ) - (α : ℝ)) / 2 * ((n : ℝ) / (d : ℝ)) ^ 2| ≤
        |(∑ k ∈ Finset.Icc 1 M, (c k : ℝ)) -
          ((β : ℝ) - (α : ℝ)) * ((M : ℝ) * ((M : ℝ) + 1) / 2)| +
        ((β : ℝ) - (α : ℝ)) * |(M : ℝ) * ((M : ℝ) + 1) / 2 - ((n : ℝ) / (d : ℝ)) ^ 2 / 2| := by
      have hEq : (∑ k ∈ Finset.Icc 1 M, (c k : ℝ)) -
          ((β : ℝ) - (α : ℝ)) / 2 * ((n : ℝ) / (d : ℝ)) ^ 2 =
          ((∑ k ∈ Finset.Icc 1 M, (c k : ℝ)) -
            ((β : ℝ) - (α : ℝ)) * ((M : ℝ) * ((M : ℝ) + 1) / 2)) +
          ((β : ℝ) - (α : ℝ)) * ((M : ℝ) * ((M : ℝ) + 1) / 2 - ((n : ℝ) / (d : ℝ)) ^ 2 / 2) := by
        ring
      rw [hEq]
      have hba_nn : (0 : ℝ) ≤ (β : ℝ) - (α : ℝ) := by linarith only [hαβR]
      calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
        _ = _ + ((β : ℝ) - (α : ℝ)) * |_| := by
            rw [abs_mul, abs_of_nonneg hba_nn]
    have hba_le : (β : ℝ) - (α : ℝ) ≤ 1 := by linarith only [hαR, hβR]
    have hmul_le : ((β : ℝ) - (α : ℝ)) *
        |(M : ℝ) * ((M : ℝ) + 1) / 2 - ((n : ℝ) / (d : ℝ)) ^ 2 / 2| ≤ (n : ℝ) / (d : ℝ) := by
      calc ((β : ℝ) - (α : ℝ)) * |(M : ℝ) * ((M : ℝ) + 1) / 2 - ((n : ℝ) / (d : ℝ)) ^ 2 / 2|
          ≤ 1 * ((n : ℝ) / (d : ℝ)) :=
            mul_le_mul hba_le hstep2 (abs_nonneg _) zero_le_one
        _ = (n : ℝ) / (d : ℝ) := one_mul _
    have htwo : 2 * (n : ℝ) / (d : ℝ) = (n : ℝ) / (d : ℝ) + (n : ℝ) / (d : ℝ) := by ring
    linarith only [htri, hstep1, hM_le, hmul_le, htwo]
  -- Step 3: Combine over d ∈ [1, n]
  have hmain_diff : |(fareyCountIn n α β : ℝ) -
      (((β : ℝ) - (α : ℝ)) / 2 * (n : ℝ) ^ 2) *
        (∑ d ∈ Finset.Icc 1 n, ((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2)| ≤
      2 * (n : ℝ) * (Real.log (n : ℝ) + 1) := by
    rw [hmobR, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 n,
            (((μ d : ℤ) : ℝ) * (∑ k ∈ Finset.Icc 1 (n / d), (c k : ℝ)) -
              ((β : ℝ) - (α : ℝ)) / 2 * (n : ℝ) ^ 2 * (((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2))|
        ≤ ∑ d ∈ Finset.Icc 1 n,
            |((μ d : ℤ) : ℝ) * (∑ k ∈ Finset.Icc 1 (n / d), (c k : ℝ)) -
              ((β : ℝ) - (α : ℝ)) / 2 * (n : ℝ) ^ 2 * (((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 n, 2 * (n : ℝ) / (d : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hfac : ((μ d : ℤ) : ℝ) * (∑ k ∈ Finset.Icc 1 (n / d), (c k : ℝ)) -
              ((β : ℝ) - (α : ℝ)) / 2 * (n : ℝ) ^ 2 * (((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2) =
              ((μ d : ℤ) : ℝ) * ((∑ k ∈ Finset.Icc 1 (n / d), (c k : ℝ)) -
                ((β : ℝ) - (α : ℝ)) / 2 * ((n : ℝ) / (d : ℝ)) ^ 2) := by ring
          rw [hfac, abs_mul]
          have hmu : |((μ d : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          calc |((μ d : ℤ) : ℝ)| * |_|
              ≤ 1 * (2 * (n : ℝ) / (d : ℝ)) :=
                mul_le_mul hmu (hinner d hd) (abs_nonneg _) zero_le_one
            _ = 2 * (n : ℝ) / (d : ℝ) := one_mul _
      _ = 2 * (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ 2 * (n : ℝ) * (Real.log (n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_le_log_add_one n hn) (by positivity)
  have hlo := (abs_le.mp hmain_diff).1
  have hzeta := sum_moebius_div_sq_ge n hn
  have hcoeff_nn : 0 ≤ ((β : ℝ) - (α : ℝ)) / 2 * (n : ℝ) ^ 2 := by
    have : 0 ≤ (β : ℝ) - (α : ℝ) := by linarith only [hαβR]
    positivity
  have hmain_ge : (1 / 8 : ℝ) * ((β : ℝ) - (α : ℝ)) * (n : ℝ) ^ 2 ≤
      (((β : ℝ) - (α : ℝ)) / 2 * (n : ℝ) ^ 2) *
        (∑ d ∈ Finset.Icc 1 n, ((μ d : ℤ) : ℝ) / (d : ℝ) ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hzeta hcoeff_nn
    linarith only [h]
  linarith only [hlo, hmain_ge]

/-! ### Section 5: Farey Gap Lemma (Cipollini Lemma 3, Bézout Proof) -/

/-- Consecutive Farey fractions `h/s < h'/s'` in `F_Q` satisfy
`h' * s = h * s' + 1` and `Q < s + s'`. -/
theorem farey_gap {Q : ℕ} {p p' : ℕ × ℕ}
    (hp : p ∈ fareyFinset Q) (hp' : p' ∈ fareyFinset Q)
    (hlt : fareyVal p < fareyVal p')
    (hgap : ∀ q ∈ fareyFinset Q, ¬ (fareyVal p < fareyVal q ∧ fareyVal q < fareyVal p')) :
    p'.1 * p.2 = p.1 * p'.2 + 1 ∧ Q < p.2 + p'.2 := by
  rcases p with ⟨h, s⟩
  rcases p' with ⟨h', s'⟩
  rw [mem_fareyFinset] at hp hp'
  rcases hp with ⟨hs1, hsQ, hhs, hcop⟩
  rcases hp' with ⟨hs'1, hs'Q, hh's', hcop'⟩
  have hcross : h * s' < h' * s := by
    unfold fareyVal at hlt
    have hs_pos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (by omega : 0 < s)
    have hs'_pos : (0 : ℚ) < (s' : ℚ) := by exact_mod_cast (by omega : 0 < s')
    rw [div_lt_div_iff₀ hs_pos hs'_pos] at hlt
    exact_mod_cast hlt
  have hlt_s : h < s := by
    by_contra hge
    have heq : h = s := by omega
    subst heq
    nlinarith
  -- Construct x/y ∈ F_Q with x * s = h * y + 1 and Q - s < y ≤ Q via Bézout
  have hbez : (1 : ℤ) = (h : ℤ) * Nat.gcdA h s + (s : ℤ) * Nat.gcdB h s := by
    have := Nat.gcd_eq_gcd_ab h s
    rw [hcop.gcd_eq_one, Nat.cast_one] at this
    exact this
  let a0 : ℤ := -Nat.gcdA h s
  let t : ℤ := ((Q : ℤ) - a0) / (s : ℤ)
  let yz : ℤ := a0 + t * (s : ℤ)
  let xz : ℤ := Nat.gcdB h s + (h : ℤ) * t
  have hs_posZ : (0 : ℤ) < (s : ℤ) := by omega
  have hmod_nn : 0 ≤ ((Q : ℤ) - a0) % (s : ℤ) := Int.emod_nonneg _ hs_posZ.ne'
  have hmod_lt : ((Q : ℤ) - a0) % (s : ℤ) < (s : ℤ) := Int.emod_lt_of_pos _ hs_posZ
  have hdiv_mod : (s : ℤ) * t + ((Q : ℤ) - a0) % (s : ℤ) = (Q : ℤ) - a0 :=
    Int.mul_ediv_add_emod ((Q : ℤ) - a0) (s : ℤ)
  have hyz_le : yz ≤ (Q : ℤ) := by dsimp only [yz]; linarith
  have hyz_gt : (Q : ℤ) - (s : ℤ) < yz := by dsimp only [yz]; linarith
  have hyz_pos : 1 ≤ yz := by omega
  have hdetZ : xz * (s : ℤ) = (h : ℤ) * yz + 1 := by
    dsimp only [xz, yz, a0]
    linear_combination -hbez
  have hxz_pos : 1 ≤ xz := by nlinarith
  have hxz_le : xz ≤ yz := by nlinarith
  set x := xz.toNat
  set y := yz.toNat
  have hx_cast : (x : ℤ) = xz := Int.toNat_of_nonneg (by omega)
  have hy_cast : (y : ℤ) = yz := Int.toNat_of_nonneg (by omega)
  have hy1 : 1 ≤ y := by omega
  have hyQ : y ≤ Q := by omega
  have hxy : x ≤ y := by omega
  have hQ_lt : Q < s + y := by omega
  have hdet : x * s = h * y + 1 := by
    have : ((x * s : ℕ) : ℤ) = ((h * y + 1 : ℕ) : ℤ) := by
      push_cast; rw [hx_cast, hy_cast]; exact hdetZ
    exact_mod_cast this
  have hcop_xy : Nat.Coprime x y := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd x y ∣ x * s := dvd_mul_of_dvd_left (Nat.gcd_dvd_left x y) s
    have hd2 : Nat.gcd x y ∣ h * y := dvd_mul_of_dvd_right (Nat.gcd_dvd_right x y) h
    have hd : Nat.gcd x y ∣ 1 := by
      have := (Nat.dvd_add_right hd2).mp (hdet ▸ hd1)
      exact this
    exact Nat.eq_one_of_dvd_one hd
  have hxy_mem : (x, y) ∈ fareyFinset Q := by
    rw [mem_fareyFinset]
    exact ⟨hy1, hyQ, hxy, hcop_xy⟩
  have hlt_xy : fareyVal (h, s) < fareyVal (x, y) := by
    unfold fareyVal
    have hs_pos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (by omega : 0 < s)
    have hy_pos : (0 : ℚ) < (y : ℚ) := by exact_mod_cast (by omega : 0 < y)
    rw [div_lt_div_iff₀ hs_pos hy_pos]
    exact_mod_cast (by omega : h * y < x * s)
  have hle_xy : fareyVal (h', s') ≤ fareyVal (x, y) := by
    by_contra hgt
    push Not at hgt
    exact hgap (x, y) hxy_mem ⟨hlt_xy, hgt⟩
  have hcross2 : h' * y ≤ x * s' := by
    unfold fareyVal at hle_xy
    have hs'_pos : (0 : ℚ) < (s' : ℚ) := by exact_mod_cast (by omega : 0 < s')
    have hy_pos : (0 : ℚ) < (y : ℚ) := by exact_mod_cast (by omega : 0 < y)
    rw [div_le_div_iff₀ hs'_pos hy_pos] at hle_xy
    exact_mod_cast hle_xy
  -- Key determinant identity: s * (x * s' - h' * y) + y * (h' * s - h * s') = s'
  have hmagic : s * (x * s' - h' * y) + y * (h' * s - h * s') = s' := by
    have hZ : (s : ℤ) * ((x : ℤ) * s' - h' * y) + (y : ℤ) * ((h' : ℤ) * s - h * s') = s' := by
      have hdet' : (x : ℤ) * s - (h : ℤ) * y = 1 := by
        have : ((x * s : ℕ) : ℤ) = ((h * y + 1 : ℕ) : ℤ) := by exact_mod_cast hdet
        push_cast at this; linarith
      linear_combination (s' : ℤ) * hdet'
    have h1 : ((s * (x * s' - h' * y) + y * (h' * s - h * s') : ℕ) : ℤ) =
        (s : ℤ) * ((x : ℤ) * s' - h' * y) + (y : ℤ) * ((h' : ℤ) * s - h * s') := by
      push_cast [Nat.cast_sub hcross2, Nat.cast_sub (le_of_lt hcross)]
      rfl
    exact_mod_cast h1.trans hZ
  have hdiff0 : x * s' - h' * y = 0 := by
    by_contra hne
    have hge1 : 1 ≤ x * s' - h' * y := by omega
    have hge2 : 1 ≤ h' * s - h * s' := by omega
    nlinarith
  have heq_cross : x * s' = h' * y := by omega
  have hval_eq : fareyVal (x, y) = fareyVal (h', s') := by
    unfold fareyVal
    have hs'_pos : (0 : ℚ) < (s' : ℚ) := by exact_mod_cast (by omega : 0 < s')
    have hy_pos : (0 : ℚ) < (y : ℚ) := by exact_mod_cast (by omega : 0 < y)
    rw [div_eq_div_iff hy_pos.ne' hs'_pos.ne']
    exact_mod_cast heq_cross
  have hpair_eq : (x, y) = (h', s') := fareyVal_injOn Q hxy_mem (by
    rw [Finset.mem_coe, mem_fareyFinset]; exact ⟨hs'1, hs'Q, hh's', hcop'⟩) hval_eq
  have hx_eq : x = h' := (Prod.mk.inj hpair_eq).1
  have hy_eq : y = s' := (Prod.mk.inj hpair_eq).2
  rw [hx_eq, hy_eq] at hdet
  rw [hy_eq] at hQ_lt
  exact ⟨hdet, hQ_lt⟩

/-- If an open subinterval `(α, β) ⊆ [0, 1]` contains no fraction of `F_Q` (`Q ≥ 1`),
then it lies inside a single consecutive gap `[h/s, h'/s']` of `F_Q`. -/
theorem exists_enclosing_farey_gap {Q : ℕ} (hQ : 1 ≤ Q) {α β : ℚ}
    (hα : 0 ≤ α) (hαβ : α < β) (hβ : β ≤ 1) (hempty : fareyCountIn Q α β = 0) :
    ∃ p p' : ℕ × ℕ,
      p ∈ fareyFinset Q ∧ p' ∈ fareyFinset Q ∧
      fareyVal p ≤ α ∧ β ≤ fareyVal p' ∧
      p'.1 * p.2 = p.1 * p'.2 + 1 ∧ Q < p.2 + p'.2 := by
  let SL := (fareyFinset Q).filter (fun p => fareyVal p ≤ α)
  let SR := (fareyFinset Q).filter (fun p => β ≤ fareyVal p)
  have hSL : SL.Nonempty := ⟨(0, 1), Finset.mem_filter.mpr
    ⟨zero_one_mem_fareyFinset hQ, by unfold fareyVal; simpa using hα⟩⟩
  have hSR : SR.Nonempty := ⟨(1, 1), Finset.mem_filter.mpr
    ⟨one_one_mem_fareyFinset hQ, by unfold fareyVal; simpa using hβ⟩⟩
  obtain ⟨p, hpL, hp_max⟩ := Finset.exists_max_image SL fareyVal hSL
  obtain ⟨p', hp'R, hp'_min⟩ := Finset.exists_min_image SR fareyVal hSR
  have hp_mem : p ∈ fareyFinset Q := (Finset.mem_filter.mp hpL).1
  have hp_le : fareyVal p ≤ α := (Finset.mem_filter.mp hpL).2
  have hp'_mem : p' ∈ fareyFinset Q := (Finset.mem_filter.mp hp'R).1
  have hp'_ge : β ≤ fareyVal p' := (Finset.mem_filter.mp hp'R).2
  have hlt : fareyVal p < fareyVal p' := lt_of_le_of_lt hp_le (lt_of_lt_of_le hαβ hp'_ge)
  have hgap : ∀ q ∈ fareyFinset Q, ¬ (fareyVal p < fareyVal q ∧ fareyVal q < fareyVal p') := by
    intro q hq ⟨h1, h2⟩
    by_cases hqα : fareyVal q ≤ α
    · have := hp_max q (Finset.mem_filter.mpr ⟨hq, hqα⟩)
      linarith
    · by_cases hqβ : β ≤ fareyVal q
      · have := hp'_min q (Finset.mem_filter.mpr ⟨hq, hqβ⟩)
        linarith
      · push Not at hqα hqβ
        have hmem : q ∈ (fareyFinset Q).filter (fun r => α < fareyVal r ∧ fareyVal r < β) :=
          Finset.mem_filter.mpr ⟨hq, hqα, hqβ⟩
        have hpos : 0 < fareyCountIn Q α β := Finset.card_pos.mpr ⟨q, hmem⟩
        omega
  obtain ⟨hdet, hsum⟩ := farey_gap hp_mem hp'_mem hlt hgap
  exact ⟨p, p', hp_mem, hp'_mem, hp_le, hp'_ge, hdet, hsum⟩

end JSP000837
