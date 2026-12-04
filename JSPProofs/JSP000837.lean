import JSPProofs.JSP000837_Totient
import JSPProofs.JSP000837_Farey
import JSPProofs.JSP000837_Det
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# JSP-000837 (Erdős Problem #1005): Similarly Ordered Farey Fractions

Let `F_n` denote the Farey sequence of order `n`, consisting of all reduced fractions
`a / b` with `0 ≤ a ≤ b ≤ n` and `1 ≤ b`, listed in increasing order. Two fractions
`a / b` and `c / d` are *similarly ordered* if `(a - c) * (b - d) ≥ 0`, and *badly
ordered* (when `a / b < c / d`) if `a < c` and `b > d`.

Mayer (1942) and Erdős (1943) asked for the asymptotic growth of the largest `f(n)`
such that any two fractions in `F_n` within index distance `f(n)` are similarly ordered
— equivalently, the minimum number of Farey fractions in `F_n` strictly between any
badly ordered pair in `F_n`. Following van Doorn's (2025) upper bound `f(n) ≤ n/4 + O(1)`
and Cipollini's (2026) matching lower bound `f(n) ≥ n/4 - o(n)`, we prove:

* `erdos_1005`: `(minBadlyOrderedGap n : ℝ) / n → 1 / 4` as `n → ∞`.
* `maxSimilarlyOrderedGap_eq_minBadlyOrderedGap`: for all `n ≥ 4`, the Mayer–Erdős
  index-gap function `maxSimilarlyOrderedGap n` equals `minBadlyOrderedGap n`.
* `erdos_1005_index_gap`: `(maxSimilarlyOrderedGap n : ℝ) / n → 1 / 4` as `n → ∞`.
-/

namespace JSP000837

open scoped BigOperators
open Filter Topology

/-! ### Section 1: Problem Definitions & Equivalence of Index-Gap and Intervening-Count -/

/-- Two pairs `(a, b)` and `(c, d)` are similarly ordered if `(a - c)(b - d) ≥ 0`. -/
def SimilarlyOrdered (p q : ℕ × ℕ) : Prop :=
  (0 : ℤ) ≤ ((p.1 : ℤ) - (q.1 : ℤ)) * ((p.2 : ℤ) - (q.2 : ℤ))

/-- A pair of fractions `(p, q)` with `p < q` is badly ordered if `p.1 < q.1` and `q.2 < p.2`. -/
def BadlyOrdered (p q : ℕ × ℕ) : Prop :=
  fareyVal p < fareyVal q ∧ p.1 < q.1 ∧ q.2 < p.2

/-- For `p, q ∈ fareyFinset n` with `fareyVal p < fareyVal q`, failing to be similarly
ordered is equivalent to being badly ordered. -/
lemma not_similarlyOrdered_iff_badlyOrdered {n : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ fareyFinset n) (hq : q ∈ fareyFinset n) (hlt : fareyVal p < fareyVal q) :
    ¬ SimilarlyOrdered p q ↔ BadlyOrdered p q := by
  rw [mem_fareyFinset] at hp hq
  have hcross : p.1 * q.2 < q.1 * p.2 := by
    unfold fareyVal at hlt
    have hp2 : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast (by omega : 0 < p.2)
    have hq2 : (0 : ℚ) < (q.2 : ℚ) := by exact_mod_cast (by omega : 0 < q.2)
    rw [div_lt_div_iff₀ hp2 hq2] at hlt
    exact_mod_cast hlt
  unfold SimilarlyOrdered BadlyOrdered
  constructor
  · intro hnot
    push Not at hnot
    refine ⟨hlt, ?_, ?_⟩
    · by_contra hge
      have h1 : (0 : ℤ) ≤ (p.1 : ℤ) - (q.1 : ℤ) := by omega
      have h2 : (p.2 : ℤ) - (q.2 : ℤ) < 0 := by nlinarith
      have hlt_cross : p.2 < q.2 := by omega
      have hge_num : q.1 ≤ p.1 := by omega
      nlinarith
    · by_contra hle
      have h2 : (p.2 : ℤ) - (q.2 : ℤ) ≤ 0 := by omega
      have h1 : (0 : ℤ) < (p.1 : ℤ) - (q.1 : ℤ) := by nlinarith
      have hlt_num : q.1 < p.1 := by omega
      have hle_den : p.2 ≤ q.2 := by omega
      nlinarith
  · rintro ⟨_, h1, h2⟩
    push Not
    have ha : (p.1 : ℤ) - (q.1 : ℤ) < 0 := by omega
    have hb : (0 : ℤ) < (p.2 : ℤ) - (q.2 : ℤ) := by omega
    nlinarith

/-- Minimum number of Farey fractions in `F_n` strictly between any badly ordered pair. -/
noncomputable def minBadlyOrderedGap (n : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ p ∈ fareyFinset n, ∃ q ∈ fareyFinset n,
    BadlyOrdered p q ∧ fareyCountIn n (fareyVal p) (fareyVal q) = k }

/-- Comparator ordering pairs in `fareyFinset n` by rational value (with lexicographic tiebreak). -/
private def fareyRel (p q : ℕ × ℕ) : Prop :=
  fareyVal p < fareyVal q ∨ (fareyVal p = fareyVal q ∧ p.1 ≤ q.1 ∧ (p.1 = q.1 → p.2 ≤ q.2))

private instance : DecidableRel fareyRel := fun p q => by
  unfold fareyRel; infer_instance

private instance : Std.Total fareyRel where
  total p q := by
    unfold fareyRel
    rcases lt_trichotomy (fareyVal p) (fareyVal q) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1
      · exact Or.inl (Or.inr ⟨h, le_of_lt h1, fun hc => absurd hc (ne_of_lt h1)⟩)
      · rcases le_total p.2 q.2 with h2 | h2
        · exact Or.inl (Or.inr ⟨h, le_of_eq h1, fun _ => h2⟩)
        · exact Or.inr (Or.inr ⟨h.symm, le_of_eq h1.symm, fun _ => h2⟩)
      · exact Or.inr (Or.inr ⟨h.symm, le_of_lt h1, fun hc => absurd hc (ne_of_lt h1)⟩)
    · exact Or.inr (Or.inl h)

private instance : IsTrans (ℕ × ℕ) fareyRel where
  trans p q r hpq hqr := by
    unfold fareyRel at hpq hqr ⊢
    rcases hpq with h1 | ⟨h1, ha1, hb1⟩
    · rcases hqr with h2 | ⟨h2, _, _⟩
      · exact Or.inl (lt_trans h1 h2)
      · exact Or.inl (h2 ▸ h1)
    · rcases hqr with h2 | ⟨h2, ha2, hb2⟩
      · exact Or.inl (h1.symm ▸ h2)
      · refine Or.inr ⟨h1.trans h2, le_trans ha1 ha2, fun heq => ?_⟩
        have hmid : p.1 = q.1 := le_antisymm ha1 (heq ▸ ha2)
        exact le_trans (hb1 hmid) (hb2 (hmid.symm.trans heq))

private instance : Std.Antisymm fareyRel where
  antisymm p q hpq hqp := by
    unfold fareyRel at hpq hqp
    rcases hpq with h1 | ⟨h1, ha1, hb1⟩
    · rcases hqp with h2 | ⟨h2, _, _⟩
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
    · rcases hqp with h2 | ⟨_, ha2, hb2⟩
      · exact absurd (h1 ▸ h2) (lt_irrefl _)
      · have h1' : p.1 = q.1 := le_antisymm ha1 ha2
        have h2' : p.2 = q.2 := le_antisymm (hb1 h1') (hb2 h1'.symm)
        exact Prod.ext h1' h2'

/-- The Farey sequence `F_n` as a strictly increasing list of reduced pairs. -/
def fareySorted (n : ℕ) : List (ℕ × ℕ) :=
  (fareyFinset n).sort fareyRel

/-- The Mayer–Erdős index-gap function: the largest `L` such that any two fractions in the
sorted Farey sequence `F_n` whose indices differ by at most `L` are similarly ordered. -/
noncomputable def maxSimilarlyOrderedGap (n : ℕ) : ℕ :=
  sSup { L : ℕ | ∀ (i j : Fin (fareySorted n).length),
    Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ L →
    SimilarlyOrdered ((fareySorted n)[i]) ((fareySorted n)[j]) }

private lemma fareySorted_mem_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ fareySorted n ↔ p ∈ fareyFinset n :=
  Finset.mem_sort fareyRel

private lemma fareySorted_strictMono {n : ℕ} {i j : Fin (fareySorted n).length} (hij : i < j) :
    fareyVal ((fareySorted n)[i]) < fareyVal ((fareySorted n)[j]) := by
  have hsorted : (fareySorted n).Pairwise fareyRel := Finset.pairwise_sort (fareyFinset n) fareyRel
  have hnodup : (fareySorted n).Nodup := Finset.sort_nodup (fareyFinset n) fareyRel
  have hrel : fareyRel ((fareySorted n)[i]) ((fareySorted n)[j]) :=
    List.pairwise_iff_getElem.mp hsorted i.1 j.1 i.2 j.2 hij
  have hne : (fareySorted n)[i] ≠ (fareySorted n)[j] := by
    intro h
    have := (List.Nodup.getElem_inj_iff hnodup).mp h
    exact ne_of_lt hij (Fin.ext this)
  rcases hrel with hlt | ⟨heq, _, _⟩
  · exact hlt
  · exfalso
    have hi : (fareySorted n)[i] ∈ fareyFinset n := fareySorted_mem_iff.mp (List.getElem_mem _)
    have hj : (fareySorted n)[j] ∈ fareyFinset n := fareySorted_mem_iff.mp (List.getElem_mem _)
    exact hne (fareyVal_injOn n hi hj heq)

private lemma fareySorted_intervening_eq {n : ℕ} {i j : Fin (fareySorted n).length} (_hij : i < j) :
    fareyCountIn n (fareyVal ((fareySorted n)[i])) (fareyVal ((fareySorted n)[j])) =
      j.1 - i.1 - 1 := by
  unfold fareyCountIn
  have hnodup : (fareySorted n).Nodup := Finset.sort_nodup (fareyFinset n) fareyRel
  have hcard : (Finset.Ioo i.1 j.1).card =
      ((fareyFinset n).filter (fun p =>
        fareyVal ((fareySorted n)[i]) < fareyVal p ∧
        fareyVal p < fareyVal ((fareySorted n)[j]))).card := by
    refine Finset.card_bij (fun k hk => (fareySorted n)[k]'(lt_trans (Finset.mem_Ioo.mp hk).2 j.2))
      ?_ ?_ ?_
    · intro k hk
      have hkm := Finset.mem_Ioo.mp hk
      have hk_lt : k < (fareySorted n).length := lt_trans hkm.2 j.2
      refine Finset.mem_filter.mpr ⟨fareySorted_mem_iff.mp (List.getElem_mem hk_lt), ?_, ?_⟩
      · exact fareySorted_strictMono (i := i) (j := ⟨k, hk_lt⟩) hkm.1
      · exact fareySorted_strictMono (i := ⟨k, hk_lt⟩) (j := j) hkm.2
    · intro k₁ hk₁ k₂ hk₂ hEq
      exact (List.Nodup.getElem_inj_iff hnodup).mp hEq
    · intro p hp
      simp only [Finset.mem_filter] at hp
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (fareySorted_mem_iff.mpr hp.1)
      have hik : i.1 < k := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with hEq | hlt
        · have : (fareySorted n)[k] = (fareySorted n)[i] := by congr 1
          rw [this] at hp; exact lt_irrefl _ hp.2.1
        · exact lt_asymm hp.2.1 (fareySorted_strictMono (i := ⟨k, hk⟩) (j := i) hlt)
      have hkj : k < j.1 := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with hEq | hlt
        · have : (fareySorted n)[k] = (fareySorted n)[j] := by congr 1; exact hEq.symm
          rw [this] at hp; exact lt_irrefl _ hp.2.2
        · exact lt_asymm hp.2.2 (fareySorted_strictMono (i := j) (j := ⟨k, hk⟩) hlt)
      exact ⟨k, Finset.mem_Ioo.mpr ⟨hik, hkj⟩, rfl⟩
  rw [← hcard, Nat.card_Ioo]

/-! ### Section 2: Reduction to Elementary Intervals -/

/-- Number of Farey fractions of order `n` strictly inside the elementary interval
`I_{a,b} = (a / b, (a + 1) / (b - 1))`. -/
def elemCount (n a b : ℕ) : ℕ :=
  fareyCountIn n ((a : ℚ) / (b : ℚ)) (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ))

/-- Every badly ordered pair `(a/b, c/d)` in `F_n` satisfies `1 ≤ a ≤ b - 2`, `3 ≤ b ≤ n`,
`Nat.Coprime a b`, and contains the elementary interval `I_{a,b} = (a/b, (a+1)/(b-1))`. -/
lemma badlyOrdered_reduces_to_elem {n : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ fareyFinset n) (hq : q ∈ fareyFinset n) (hbad : BadlyOrdered p q) :
    1 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ 3 ≤ p.2 ∧ p.2 ≤ n ∧ Nat.Coprime p.1 p.2 ∧
      elemCount n p.1 p.2 ≤ fareyCountIn n (fareyVal p) (fareyVal q) := by
  rw [mem_fareyFinset] at hp hq
  rcases hp with ⟨hp2_1, hp2_n, hp12, hcop_p⟩
  rcases hq with ⟨hq2_1, _, hq12, _⟩
  rcases hbad with ⟨_, hnum, hden⟩
  have hp1_1 : 1 ≤ p.1 := by
    by_contra h0
    have ha0 : p.1 = 0 := by omega
    rw [ha0, Nat.coprime_zero_left] at hcop_p
    omega
  have hp1_le : p.1 + 2 ≤ p.2 := by omega
  have hp2_3 : 3 ≤ p.2 := by omega
  refine ⟨hp1_1, hp1_le, hp2_3, hp2_n, hcop_p, ?_⟩
  apply fareyCountIn_mono_interval le_rfl
  unfold fareyVal
  have h1 : (0 : ℚ) < ((p.2 - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p.2 - 1)
  have h2 : (0 : ℚ) < (q.2 : ℚ) := by exact_mod_cast (by omega : 0 < q.2)
  rw [div_le_div_iff₀ h1 h2]
  have hnum' : p.1 + 1 ≤ q.1 := by omega
  have hden' : q.2 ≤ p.2 - 1 := by omega
  exact_mod_cast (Nat.mul_le_mul hnum' hden')

/-! ### Section 3: Exact Totient Sum Identities & Perturbation Bounds -/

/-- Exact identity relating Cipollini's `B_μ(r, w)` sum to `S_tot` increments. -/
private lemma B_sum_eq_sub {μ : ℝ} (hμ : 1 ≤ μ) {r w : ℕ} (hr : 1 ≤ r) (hw : 1 ≤ w) :
    ∑ e ∈ Finset.Ico 1 ⌈μ * ((r + w : ℕ) : ℝ)⌉₊,
      max (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 *
        ((Nat.totient e : ℝ) / (e : ℝ)) =
      μ * (S_tot (μ * ((r + w : ℕ) : ℝ)) - S_tot (μ * (r : ℝ))) := by
  have hμ_pos : 0 < μ := by linarith only [hμ]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hrw_pos : (0 : ℝ) < ((r + w : ℕ) : ℝ) := by positivity
  have hceil_le : ⌈μ * (r : ℝ)⌉₊ ≤ ⌈μ * ((r + w : ℕ) : ℝ)⌉₊ := by
    apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_left _ hμ_pos.le
    exact_mod_cast (by omega : r ≤ r + w)
  have hSr_ext : S_tot (μ * (r : ℝ)) =
      ∑ e ∈ Finset.Ico 1 ⌈μ * ((r + w : ℕ) : ℝ)⌉₊,
        if (e : ℝ) < μ * (r : ℝ) then
          (1 - (e : ℝ) / (μ * (r : ℝ))) * ((Nat.totient e : ℝ) / (e : ℝ))
        else 0 := by
    unfold S_tot
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp only [Finset.mem_Ico, Finset.mem_filter]
    rw [← Nat.lt_ceil]
    constructor
    · intro h; exact ⟨⟨h.1, lt_of_lt_of_le h.2 hceil_le⟩, h.2⟩
    · intro h; exact ⟨h.1.1, h.2⟩
  rw [hSr_ext]
  unfold S_tot
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he_lt : (e : ℝ) < μ * ((r + w : ℕ) : ℝ) := Nat.lt_ceil.mp (Finset.mem_Ico.mp he).2
  have he_nn : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  by_cases her : (e : ℝ) < μ * (r : ℝ)
  · simp only [her, ↓reduceIte]
    have hle1 : (e : ℝ) / (r : ℝ) ≤ μ := le_of_lt ((div_lt_iff₀ hr_pos).mpr her)
    have hmin : min μ ((e : ℝ) / (r : ℝ)) = (e : ℝ) / (r : ℝ) := min_eq_right hle1
    have hpos : 0 ≤ (e : ℝ) / (r : ℝ) - (e : ℝ) / ((r + w : ℕ) : ℝ) := by
      have : (e : ℝ) / ((r + w : ℕ) : ℝ) ≤ (e : ℝ) / (r : ℝ) :=
        div_le_div_of_nonneg_left he_nn hr_pos (by exact_mod_cast (by omega : r ≤ r + w))
      linarith only [this]
    rw [hmin, max_eq_left hpos]
    field_simp [hμ_pos.ne', hr_pos.ne', hrw_pos.ne']
    ring
  · simp only [her, ↓reduceIte]
    push Not at her
    have hge1 : μ ≤ (e : ℝ) / (r : ℝ) := (le_div_iff₀ hr_pos).mpr her
    have hmin : min μ ((e : ℝ) / (r : ℝ)) = μ := min_eq_left hge1
    have hpos : 0 ≤ μ - (e : ℝ) / ((r + w : ℕ) : ℝ) := by
      have : (e : ℝ) / ((r + w : ℕ) : ℝ) < μ := (div_lt_iff₀ hrw_pos).mpr he_lt
      linarith only [this]
    rw [hmin, max_eq_left hpos, sub_zero]
    field_simp [hμ_pos.ne', hrw_pos.ne']

/-- Lower bound `B_μ(r, w) ≥ μ^2 * w / 4` directly from `S_increment_ge`. -/
private lemma B_sum_ge {μ : ℝ} (hμ : 1 ≤ μ) {r w : ℕ} (hr : 1 ≤ r) (hw : 1 ≤ w) :
    μ ^ 2 * (w : ℝ) / 4 ≤
      ∑ e ∈ Finset.Ico 1 ⌈μ * ((r + w : ℕ) : ℝ)⌉₊,
        max (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 *
          ((Nat.totient e : ℝ) / (e : ℝ)) := by
  rw [B_sum_eq_sub hμ hr hw]
  have h1 : 1 ≤ μ * (r : ℝ) := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have h2 : 1 ≤ μ * (w : ℝ) := by
    have : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    nlinarith
  have hinc := S_increment_ge h1 h2
  have hadd : μ * (r : ℝ) + μ * (w : ℝ) = μ * ((r + w : ℕ) : ℝ) := by push_cast; ring
  rw [hadd] at hinc
  have hμ_nn : 0 ≤ μ := by linarith only [hμ]
  have hmul := mul_le_mul_of_nonneg_left hinc hμ_nn
  linarith only [hmul]

/-- Exact identity `∑_{e < μ m} max(μ - e/m, 0) (φ(e)/e) = μ * S_tot(μ m)`. -/
private lemma T_sum_eq {μ : ℝ} (hμ : 0 < μ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ e ∈ Finset.Ico 1 ⌈μ * (m : ℝ)⌉₊,
      max (μ - (e : ℝ) / (m : ℝ)) 0 * ((Nat.totient e : ℝ) / (e : ℝ)) =
      μ * S_tot (μ * (m : ℝ)) := by
  unfold S_tot
  rw [Finset.mul_sum]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  refine Finset.sum_congr rfl fun e he => ?_
  have he_lt : (e : ℝ) < μ * (m : ℝ) := Nat.lt_ceil.mp (Finset.mem_Ico.mp he).2
  have hpos : 0 ≤ μ - (e : ℝ) / (m : ℝ) := by
    have : (e : ℝ) / (m : ℝ) < μ := (div_lt_iff₀ hm_pos).mpr he_lt
    linarith only [this]
  rw [max_eq_left hpos]
  field_simp [hμ.ne', hm_pos.ne']

private lemma S_tot_nonneg (x : ℝ) : 0 ≤ S_tot x := by
  unfold S_tot
  apply Finset.sum_nonneg
  intro e he
  have he_lt : (e : ℝ) < x := Nat.lt_ceil.mp (Finset.mem_Ico.mp he).2
  have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
  have hx_pos : 0 < x := by
    have : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
    linarith
  have h1 : 0 ≤ 1 - (e : ℝ) / x := by
    have : (e : ℝ) / x < 1 := (div_lt_one hx_pos).mpr he_lt
    linarith
  exact mul_nonneg h1 (by positivity)

/-- Lipschitz comparison: reducing one argument of `min` by `δ ≥ 0` reduces `max(min a c - d, 0)`
by at most `δ`. -/
private lemma max_min_sub_lip {a c d δ : ℝ} (hδ : 0 ≤ δ) :
    max (min a c - d) 0 - δ ≤ max (min a (c - δ) - d) 0 := by
  have hmin : min a c - δ ≤ min a (c - δ) := by
    apply le_min
    · linarith [min_le_left a c]
    · linarith [min_le_right a c]
  have hmax : max (min a c - d) 0 - δ ≤ max (min a c - d - δ) 0 := by
    by_cases h : min a c - d ≤ 0
    · rw [max_eq_right h]; linarith [le_max_right (min a c - d - δ) 0]
    · push Not at h
      rw [max_eq_left h.le]
      exact le_max_left _ _
  have hmono : max (min a c - d - δ) 0 ≤ max (min a (c - δ) - d) 0 :=
    max_le_max_right 0 (by linarith only [hmin])
  linarith only [hmax, hmono]

/-! ### Section 4: Pure-Integer `Q = ⌊b^{3/4}⌋` Bounds & Elementary `log^8 / n → 0` -/

private lemma Q_pow4_le (b : ℕ) : (Nat.sqrt (b * Nat.sqrt b)) ^ 4 ≤ b ^ 3 := by
  set s := Nat.sqrt b
  set Q := Nat.sqrt (b * s)
  have hs : s ^ 2 ≤ b := by simpa [sq] using Nat.sqrt_le b
  have hQ : Q ^ 2 ≤ b * s := by simpa [sq] using Nat.sqrt_le (b * s)
  calc Q ^ 4 = (Q ^ 2) ^ 2 := by ring
    _ ≤ (b * s) ^ 2 := Nat.pow_le_pow_left hQ 2
    _ = b ^ 2 * s ^ 2 := by ring
    _ ≤ b ^ 2 * b := Nat.mul_le_mul_left (b ^ 2) hs
    _ = b ^ 3 := by ring

private lemma b_pow3_le_32_Q_pow4 {b : ℕ} (hb : 16 ≤ b) :
    b ^ 3 ≤ 32 * (Nat.sqrt (b * Nat.sqrt b)) ^ 4 ∧ 1 ≤ Nat.sqrt (b * Nat.sqrt b) := by
  set s := Nat.sqrt b
  set Q := Nat.sqrt (b * s)
  have hs4 : 4 ≤ s := (Nat.le_sqrt).mpr (by omega)
  have hs_lt : b < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt b
  have hs_dbl : (s + 1) ^ 2 ≤ 2 * s ^ 2 := by nlinarith
  have hb_le : b ≤ 2 * s ^ 2 := by omega
  have hQ8 : 8 ≤ Q := (Nat.le_sqrt).mpr (by nlinarith)
  have hQ_lt : b * s < (Q + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (b * s)
  have hQ_dbl : (Q + 1) ^ 2 ≤ 2 * Q ^ 2 := by nlinarith
  have hbs_le : b * s ≤ 2 * Q ^ 2 := by omega
  refine ⟨?_, by omega⟩
  calc b ^ 3 = b ^ 2 * b := by ring
    _ ≤ b ^ 2 * (2 * s ^ 2) := Nat.mul_le_mul_left (b ^ 2) hb_le
    _ = 2 * (b * s) ^ 2 := by ring
    _ ≤ 2 * (2 * Q ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbs_le 2)
    _ = 8 * Q ^ 4 := by ring
    _ ≤ 32 * Q ^ 4 := by nlinarith

private lemma one_le_log_of_ge_three {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he : Real.exp 1 ≤ (n : ℝ) := le_trans (le_of_lt Real.exp_one_lt_d9) (by linarith)
  have := Real.log_le_log (Real.exp_pos 1) he
  simpa [Real.log_exp] using this

/-- Elementary `log^8 / n → 0` via the 9th-term Taylor bound `y^9 / 9! ≤ exp y` (no `rpow`). -/
private lemma tendsto_log_add_one_pow8_div :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ) + 1) ^ 8 / (n : ℝ)) atTop (nhds 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (256 * (Nat.factorial 9 : ℝ)) / Real.log (n : ℝ))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine squeeze_zero' ?_ ?_ hinv
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_three hn
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have htaylor : (Real.log (n : ℝ)) ^ 9 / (Nat.factorial 9 : ℝ) ≤ (n : ℝ) := by
      have h := Real.pow_div_factorial_le_exp (Real.log (n : ℝ)) hlog_pos.le 9
      rwa [Real.exp_log hn_pos] at h
    have hfac_pos : (0 : ℝ) < (Nat.factorial 9 : ℝ) := by positivity
    have hsum_le : Real.log (n : ℝ) + 1 ≤ 2 * Real.log (n : ℝ) := by linarith
    have hpow8 : (Real.log (n : ℝ) + 1) ^ 8 ≤ 256 * (Real.log (n : ℝ)) ^ 8 := by
      have h := pow_le_pow_left₀ (by linarith) hsum_le 8
      calc (Real.log (n : ℝ) + 1) ^ 8 ≤ (2 * Real.log (n : ℝ)) ^ 8 := h
        _ = 256 * (Real.log (n : ℝ)) ^ 8 := by ring
    have hkey : (Real.log (n : ℝ)) ^ 9 ≤ (Nat.factorial 9 : ℝ) * (n : ℝ) := by
      have := (div_le_iff₀ hfac_pos).mp htaylor
      linarith
    rw [div_le_div_iff₀ hn_pos hlog_pos]
    have hpow9 : (Real.log (n : ℝ)) ^ 8 * Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ 9 := by ring
    nlinarith only [hpow8, hkey, hpow9, hlog_pos]

private lemma error_divisor_sum_le {n M : ℕ} (hMn : M ≤ 6 * n + 2) (hn : 3 ≤ n) :
    ∑ e ∈ Finset.Ico 1 M, 3 * (e.divisors.card : ℝ) ≤
      12 * (M : ℝ) * (Real.log (n : ℝ) + 1) := by
  by_cases hM1 : M ≤ 1
  · have hempty : Finset.Ico 1 M = ∅ := by
      ext e; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  · have hM_ge : 1 ≤ M - 1 := by omega
    have hIco : Finset.Ico 1 M = Finset.Icc 1 (M - 1) := by
      ext e; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco, ← Finset.mul_sum]
    have hdiv := sum_divisors_card_le (M - 1) hM_ge
    have hM1_le : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
    have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_three hn
    have hlogM : Real.log ((M - 1 : ℕ) : ℝ) + 1 ≤ 4 * (Real.log (n : ℝ) + 1) := by
      have hle_nat : M - 1 ≤ 7 * n := by omega
      have hpos1 : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by positivity
      have hleR : ((M - 1 : ℕ) : ℝ) ≤ 7 * (n : ℝ) := by exact_mod_cast hle_nat
      have hlog_le : Real.log ((M - 1 : ℕ) : ℝ) ≤ Real.log (7 * (n : ℝ)) :=
        Real.log_le_log hpos1 hleR
      rw [Real.log_mul (by norm_num) (by positivity)] at hlog_le
      have hlog7 : Real.log 7 ≤ 3 := by
        have h7 : (7 : ℝ) ≤ Real.exp 3 := by
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (7 : ℝ) ≤ 2 ^ 3 := by norm_num
            _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
            _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        have := Real.log_le_log (by norm_num) h7
        simpa [Real.log_exp] using this
      linarith only [hlog_le, hlog7, hlog1]
    have hprod : ((M - 1 : ℕ) : ℝ) * (Real.log ((M - 1 : ℕ) : ℝ) + 1) ≤
        (M : ℝ) * (4 * (Real.log (n : ℝ) + 1)) := by
      have hnn : 0 ≤ Real.log ((M - 1 : ℕ) : ℝ) + 1 := by
        have : 0 ≤ Real.log ((M - 1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hM_ge)
        linarith
      exact mul_le_mul hM1_le hlogM hnn (Nat.cast_nonneg M)
    linarith only [hdiv, hprod]

/-! ### Section 5: Modular Case Proofs for Elementary Interval Lower Bound -/

/-- Case 1 (`b ≤ n / (32 * L)`): `uniform_farey_count_lower` gives `elemCount n a b ≥ n / 4`. -/
private lemma elemCount_case_small_b {n a b : ℕ} {ε : ℝ}
    (hn3 : 3 ≤ n) (hab : a + 2 ≤ b) (hb3 : 3 ≤ b) (hε : 0 < ε)
    (hb_small : (b : ℝ) ≤ (n : ℝ) / (32 * (Real.log (n : ℝ) + 1))) :
    (1 / 4 - ε) * (n : ℝ) ≤ (elemCount n a b : ℝ) := by
  set L : ℝ := Real.log (n : ℝ) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by
    have : 1 ≤ b - 1 := by omega
    positivity
  have hL2 : 2 ≤ L := by dsimp only [L]; linarith [one_le_log_of_ge_three hn3]
  have hα0 : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) := by positivity
  have hβ1 : (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ)) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (by omega : 0 < b - 1))]
    exact_mod_cast (by omega : a + 1 ≤ b - 1)
  have hlen : (1 : ℝ) / (b : ℝ) ≤
      ((((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ) : ℚ) : ℝ) -
      (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) := by
    push_cast
    have hcast : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ b)
    rw [hcast]
    have hne : (b : ℝ) - 1 ≠ 0 := by linarith [hcast, hb1_pos]
    have hdiff : (((a : ℝ) + 1) / ((b : ℝ) - 1) - (a : ℝ) / (b : ℝ)) - 1 / (b : ℝ) =
        ((a : ℝ) + 1) / ((b : ℝ) * ((b : ℝ) - 1)) := by
      field_simp [hb_pos.ne', hne]; ring
    have hnn : 0 ≤ ((a : ℝ) + 1) / ((b : ℝ) * ((b : ℝ) - 1)) := by
      have : 0 < (b : ℝ) - 1 := by linarith [hcast, hb1_pos]
      positivity
    linarith only [hdiff, hnn]
  have hαβ : ((a : ℚ) / (b : ℚ)) ≤ (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ)) := by
    have : (0 : ℝ) ≤ ((((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ) : ℚ) : ℝ) -
        (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) := le_trans (by positivity) hlen
    exact_mod_cast (show (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) ≤
      ((((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ) : ℚ) : ℝ) by linarith)
  have hunif := uniform_farey_count_lower (by omega : 1 ≤ n) hα0 hαβ hβ1
  have hquad : 4 * (n : ℝ) * L ≤ (1 / 8 : ℝ) * (1 / (b : ℝ)) * (n : ℝ) ^ 2 := by
    have hbL : 32 * L * (b : ℝ) ≤ (n : ℝ) := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * L)).mp hb_small
      linarith
    have hdiv := div_le_div_of_nonneg_right hbL hb_pos.le
    have hmul := mul_le_mul_of_nonneg_right hdiv hn_pos.le
    have hL1 : 32 * L * (b : ℝ) / (b : ℝ) * (n : ℝ) = 32 * (n : ℝ) * L := by
      field_simp [hb_pos.ne']
    have hR1 : (n : ℝ) / (b : ℝ) * (n : ℝ) = (1 / (b : ℝ)) * (n : ℝ) ^ 2 := by ring
    rw [hL1, hR1] at hmul
    linarith only [hmul]
  have hmain : (1 / 8 : ℝ) * (1 / (b : ℝ)) * (n : ℝ) ^ 2 ≤
      (1 / 8 : ℝ) * (((((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ) : ℚ) : ℝ) -
        (((a : ℚ) / (b : ℚ) : ℚ) : ℝ)) * (n : ℝ) ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hlen (by norm_num)
  change (1 / 4 - ε) * (n : ℝ) ≤ (fareyCountIn n ((a : ℚ) / (b : ℚ))
    (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ)) : ℝ)
  nlinarith only [hunif, hmain, hquad, hL2, hε, hn_pos]

/-- Case 2: `I_{a,b}` contains a reduced fraction `(h, s) ∈ F_Q` strictly inside it. -/
private lemma elemCount_case_small_rat {n a b Q : ℕ} {ε : ℝ}
    (hn3 : 3 ≤ n) (_ha : 1 ≤ a) (hab : a + 2 ≤ b) (hb3 : 3 ≤ b) (hbn : b ≤ n)
    (hε : 0 < ε) (hQ4_le : Q ^ 4 ≤ b ^ 3) (hQ_le_b : Q ≤ b)
    (hb_big : (n : ℝ) / (32 * (Real.log (n : ℝ) + 1)) < (b : ℝ))
    (hL_small : (Real.log (n : ℝ) + 1) ^ 8 / (n : ℝ) ≤ ε ^ 4 / (10 : ℝ) ^ 24)
    (hsmall : 0 < fareyCountIn Q ((a : ℚ) / (b : ℚ)) (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ))) :
    (1 / 4 - ε) * (n : ℝ) ≤ (elemCount n a b : ℝ) := by
  set L : ℝ := Real.log (n : ℝ) + 1
  set μ : ℝ := (n : ℝ) / (b : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hL2 : 2 ≤ L := by dsimp only [L]; linarith [one_le_log_of_ge_three hn3]
  have hμ1 : 1 ≤ μ := (one_le_div hb_pos).mpr (by exact_mod_cast hbn)
  unfold fareyCountIn at hsmall
  obtain ⟨⟨h, s⟩, hhs_mem⟩ := Finset.card_pos.mp hsmall
  simp only [Finset.mem_filter, mem_fareyFinset] at hhs_mem
  rcases hhs_mem with ⟨⟨hs1, hsQ, hhs_le, hcop_hs⟩, hloQ, hhiQ⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hu_pos_nat : a * s < b * h := by
    unfold fareyVal at hloQ
    have h1 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
    have h2 : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (by omega : 0 < s)
    rw [div_lt_div_iff₀ h1 h2] at hloQ
    have : a * s < h * b := by exact_mod_cast hloQ
    linarith
  have hv_pos_nat : (b - 1) * h < (a + 1) * s := by
    unfold fareyVal at hhiQ
    have h1 : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (by omega : 0 < s)
    have h2 : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
    rw [div_lt_div_iff₀ h1 h2] at hhiQ
    have : h * (b - 1) < (a + 1) * s := by exact_mod_cast hhiQ
    linarith
  have hh1 : 1 ≤ h := by
    by_contra h0
    have : h = 0 := by omega
    subst this; nlinarith
  have hhs_lt : h < s := by
    by_contra hge
    have heq : h = s := by omega
    rw [heq] at hv_pos_nat
    have hlt : b - 1 < a + 1 := Nat.lt_of_mul_lt_mul_right hv_pos_nat
    omega
  set u := b * h - a * s
  set v := (a + 1) * s - (b - 1) * h
  have hu1 : 1 ≤ u := by omega
  have hv1 : 1 ≤ v := by omega
  have huv_eq : u + v = s + h := by
    have h1 : b * h = (b - 1) * h + h := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ b)
      nlinarith
    have h2 : (a + 1) * s = a * s + s := by ring
    dsimp only [u, v]
    omega
  have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  set Mu := ⌈μ * (u : ℝ)⌉₊
  set Mv := ⌈μ * (v : ℝ)⌉₊
  let SL := (Finset.Ico 1 Mu).biUnion
    (fun e => detLeftSet h s e n ((b : ℝ) * (e : ℝ) / (u : ℝ)) ((n : ℝ) + 1))
  let SR := (Finset.Ico 1 Mv).biUnion
    (fun e => detRightSet h s e n ((b : ℝ) * (e : ℝ) / (v : ℝ)) ((n : ℝ) + 1))
  have hSL_sub : SL ⊆ (fareyFinset n).filter (fun p =>
      ((a : ℚ) / (b : ℚ)) < fareyVal p ∧ fareyVal p < fareyVal (h, s)) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨e, he, hp'⟩
    simp only [detLeftSet, Finset.mem_filter] at hp'
    have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
    have hbe_lt : b * e < u * p.2 := by
      have h1 : (b : ℝ) * (e : ℝ) < (u : ℝ) * (p.2 : ℝ) := by
        have := (div_lt_iff₀ hu_pos).mp hp'.2.2.1; linarith
      exact_mod_cast h1
    have hp2_pos : 0 < p.2 := by
      have := (mem_fareyFinset.mp hp'.1).1; omega
    have hcross1 : a * p.2 < p.1 * b := by
      have hu_eq : u + a * s = b * h := by omega
      have hdet : h * p.2 = s * p.1 + e := hp'.2.1
      nlinarith only [hu_eq, hdet, hbe_lt, hs1]
    have hcross2 : p.1 * s < h * p.2 := by
      have hdet : h * p.2 = s * p.1 + e := hp'.2.1
      nlinarith only [hdet, he1]
    refine Finset.mem_filter.mpr ⟨hp'.1, ?_, ?_⟩
    · unfold fareyVal
      have h1 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
      have h2 : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hp2_pos
      rw [div_lt_div_iff₀ h1 h2]; exact_mod_cast hcross1
    · unfold fareyVal
      have h1 : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hp2_pos
      have h2 : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (by omega : 0 < s)
      rw [div_lt_div_iff₀ h1 h2]; exact_mod_cast hcross2
  have hSR_sub : SR ⊆ (fareyFinset n).filter (fun p =>
      fareyVal (h, s) < fareyVal p ∧ fareyVal p < (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ))) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨e, he, hp'⟩
    simp only [detRightSet, Finset.mem_filter] at hp'
    have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
    have hbe_lt : b * e < v * p.2 := by
      have h1 : (b : ℝ) * (e : ℝ) < (v : ℝ) * (p.2 : ℝ) := by
        have := (div_lt_iff₀ hv_pos).mp hp'.2.2.1; linarith
      exact_mod_cast h1
    have hp2_pos : 0 < p.2 := by
      have := (mem_fareyFinset.mp hp'.1).1; omega
    have hcross1 : h * p.2 < p.1 * s := by
      have hdet : s * p.1 = h * p.2 + e := hp'.2.1
      nlinarith only [hdet, he1]
    have hcross2 : p.1 * (b - 1) < (a + 1) * p.2 := by
      have hv_eq : v + (b - 1) * h = (a + 1) * s := by omega
      have hdet : s * p.1 = h * p.2 + e := hp'.2.1
      have hbe' : (b - 1) * e < v * p.2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_right e (Nat.sub_le b 1)) hbe_lt
      nlinarith only [hv_eq, hdet, hbe', hs1]
    refine Finset.mem_filter.mpr ⟨hp'.1, ?_, ?_⟩
    · unfold fareyVal
      have h1 : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (by omega : 0 < s)
      have h2 : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hp2_pos
      rw [div_lt_div_iff₀ h1 h2]; exact_mod_cast hcross1
    · unfold fareyVal
      have h1 : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hp2_pos
      have h2 : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
      rw [div_lt_div_iff₀ h1 h2]; exact_mod_cast hcross2
  have hdisj_LR : Disjoint SL SR := by
    rw [Finset.disjoint_left]
    intro p hpL hpR
    have h1 := (Finset.mem_filter.mp (hSL_sub hpL)).2.2
    have h2 := (Finset.mem_filter.mp (hSR_sub hpR)).2.1
    exact lt_asymm h1 h2
  have htot_sub : SL ∪ SR ⊆ (fareyFinset n).filter (fun p =>
      ((a : ℚ) / (b : ℚ)) < fareyVal p ∧
      fareyVal p < (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ))) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpL | hpR
    · have h1 := Finset.mem_filter.mp (hSL_sub hpL)
      exact Finset.mem_filter.mpr ⟨h1.1, h1.2.1, lt_trans h1.2.2 hhiQ⟩
    · have h2 := Finset.mem_filter.mp (hSR_sub hpR)
      exact Finset.mem_filter.mpr ⟨h2.1, lt_trans hloQ h2.2.1, h2.2.2⟩
  have hSL_card : SL.card = ∑ e ∈ Finset.Ico 1 Mu,
      (detLeftSet h s e n ((b : ℝ) * (e : ℝ) / (u : ℝ)) ((n : ℝ) + 1)).card := by
    apply Finset.card_biUnion
    intro e₁ _ e₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [detLeftSet, Finset.mem_filter] at hp1 hp2
    omega
  have hSR_card : SR.card = ∑ e ∈ Finset.Ico 1 Mv,
      (detRightSet h s e n ((b : ℝ) * (e : ℝ) / (v : ℝ)) ((n : ℝ) + 1)).card := by
    apply Finset.card_biUnion
    intro e₁ _ e₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [detRightSet, Finset.mem_filter] at hp1 hp2
    omega
  have hSL_ge : (b : ℝ) / (s : ℝ) * (μ * S_tot (μ * (u : ℝ))) -
      ∑ e ∈ Finset.Ico 1 Mu, 3 * (e.divisors.card : ℝ) ≤ (SL.card : ℝ) := by
    rw [hSL_card, Nat.cast_sum, ← T_sum_eq (by linarith only [hμ1]) hu1, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
    have hL_ge : (e : ℝ) / (h : ℝ) ≤ (b : ℝ) * (e : ℝ) / (u : ℝ) := by
      have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
      rw [div_le_div_iff₀ hh_pos hu_pos]
      have hu_le : u ≤ b * h := by omega
      have hu_leR : (u : ℝ) ≤ (b : ℝ) * (h : ℝ) := by exact_mod_cast hu_le
      nlinarith only [hu_leR, Nat.cast_nonneg (α := ℝ) e]
    have hdet := detLeftSet_card_ge (n := n) (U := (n : ℝ) + 1) hs1 hh1 hhs_le hcop_hs he1 hL_ge
    have hmin : min (n : ℝ) ((n : ℝ) + 1) = (n : ℝ) := min_eq_left (by linarith)
    rw [hmin] at hdet
    have hscale : (b : ℝ) / (s : ℝ) * (max (μ - (e : ℝ) / (u : ℝ)) 0 * ((Nat.totient e : ℝ) / (e : ℝ))) =
        max ((n : ℝ) - (b : ℝ) * (e : ℝ) / (u : ℝ)) 0 / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by
      have hEq : (b : ℝ) * (μ - (e : ℝ) / (u : ℝ)) = (n : ℝ) - (b : ℝ) * (e : ℝ) / (u : ℝ) := by
        dsimp only [μ]; field_simp [hb_pos.ne', hu_pos.ne']
      have hmax : (b : ℝ) * max (μ - (e : ℝ) / (u : ℝ)) 0 =
          max ((n : ℝ) - (b : ℝ) * (e : ℝ) / (u : ℝ)) 0 := by
        rw [mul_max_of_nonneg _ _ hb_pos.le, mul_zero, hEq]
      calc (b : ℝ) / (s : ℝ) * (max (μ - (e : ℝ) / (u : ℝ)) 0 * ((Nat.totient e : ℝ) / (e : ℝ)))
          = ((b : ℝ) * max (μ - (e : ℝ) / (u : ℝ)) 0) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by ring
        _ = max ((n : ℝ) - (b : ℝ) * (e : ℝ) / (u : ℝ)) 0 / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by
            rw [hmax]
    linarith only [hdet, hscale]
  have hSR_ge : (b : ℝ) / (s : ℝ) * (μ * S_tot (μ * (v : ℝ))) -
      ∑ e ∈ Finset.Ico 1 Mv, 3 * (e.divisors.card : ℝ) ≤ (SR.card : ℝ) := by
    rw [hSR_card, Nat.cast_sum, ← T_sum_eq (by linarith only [hμ1]) hv1, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
    have hL_ge : (e : ℝ) / ((s - h : ℕ) : ℝ) ≤ (b : ℝ) * (e : ℝ) / (v : ℝ) := by
      have hsh_pos : (0 : ℝ) < ((s - h : ℕ) : ℝ) := by
        have : 1 ≤ s - h := by omega
        positivity
      rw [div_le_div_iff₀ hsh_pos hv_pos]
      have hv_le : v ≤ b * (s - h) := by
        have h1 : (b - 1) * (s - h) + (b - 1) * h = (b - 1) * s := by
          rw [← mul_add, Nat.sub_add_cancel hhs_le]
        have h2 : (a + 1) * s ≤ (b - 1) * s := Nat.mul_le_mul_right s (by omega)
        have h3 : v ≤ (b - 1) * (s - h) := by omega
        have h4 : (b - 1) * (s - h) ≤ b * (s - h) := Nat.mul_le_mul_right _ (Nat.sub_le b 1)
        exact le_trans h3 h4
      have hv_leR : (v : ℝ) ≤ (b : ℝ) * ((s - h : ℕ) : ℝ) := by exact_mod_cast hv_le
      nlinarith only [hv_leR, Nat.cast_nonneg (α := ℝ) e]
    have hdet := detRightSet_card_ge (n := n) (U := (n : ℝ) + 1) hhs_lt hcop_hs he1 hL_ge
    have hmin : min (n : ℝ) ((n : ℝ) + 1) = (n : ℝ) := min_eq_left (by linarith)
    rw [hmin] at hdet
    have hscale : (b : ℝ) / (s : ℝ) * (max (μ - (e : ℝ) / (v : ℝ)) 0 * ((Nat.totient e : ℝ) / (e : ℝ))) =
        max ((n : ℝ) - (b : ℝ) * (e : ℝ) / (v : ℝ)) 0 / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by
      have hEq : (b : ℝ) * (μ - (e : ℝ) / (v : ℝ)) = (n : ℝ) - (b : ℝ) * (e : ℝ) / (v : ℝ) := by
        dsimp only [μ]; field_simp [hb_pos.ne', hv_pos.ne']
      have hmax : (b : ℝ) * max (μ - (e : ℝ) / (v : ℝ)) 0 =
          max ((n : ℝ) - (b : ℝ) * (e : ℝ) / (v : ℝ)) 0 := by
        rw [mul_max_of_nonneg _ _ hb_pos.le, mul_zero, hEq]
      calc (b : ℝ) / (s : ℝ) * (max (μ - (e : ℝ) / (v : ℝ)) 0 * ((Nat.totient e : ℝ) / (e : ℝ)))
          = ((b : ℝ) * max (μ - (e : ℝ) / (v : ℝ)) 0) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by ring
        _ = max ((n : ℝ) - (b : ℝ) * (e : ℝ) / (v : ℝ)) 0 / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by
            rw [hmax]
    linarith only [hdet, hscale]
  have hS_sum : (s : ℝ) / 4 ≤ S_tot (μ * (u : ℝ)) + S_tot (μ * (v : ℝ)) := by
    by_cases hu2 : 2 ≤ u
    · by_cases hv2 : 2 ≤ v
      · have h1 := S_ge_quarter (x := μ * (u : ℝ)) (by
          have h2' : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
          nlinarith only [hμ1, h2'])
        have h2 := S_ge_quarter (x := μ * (v : ℝ)) (by
          have h2' : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv2
          nlinarith only [hμ1, h2'])
        have h3 : (s : ℝ) ≤ μ * (u : ℝ) + μ * (v : ℝ) := by
          have huvR : (u : ℝ) + (v : ℝ) = (s : ℝ) + (h : ℝ) := by exact_mod_cast huv_eq
          have hh_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
          have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
          nlinarith only [huvR, hμ1, hh_nn, hs_nn]
        linarith only [h1, h2, h3]
      · have hu_ge : s ≤ u := by omega
        have hs2 : 2 ≤ s := by omega
        have h1 := S_ge_quarter (x := μ * (u : ℝ)) (by
          have h2' : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (le_trans hs2 hu_ge)
          nlinarith only [hμ1, h2'])
        have h2 := S_tot_nonneg (μ * (v : ℝ))
        have h3 : (s : ℝ) ≤ μ * (u : ℝ) := by
          have hsu : (s : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge
          nlinarith only [hμ1, hsu, hs_pos]
        linarith only [h1, h2, h3]
    · have hv_ge : s ≤ v := by omega
      have hs2 : 2 ≤ s := by omega
      have h1 := S_tot_nonneg (μ * (u : ℝ))
      have h2 := S_ge_quarter (x := μ * (v : ℝ)) (by
        have h2' : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (le_trans hs2 hv_ge)
        nlinarith only [hμ1, h2'])
      have h3 : (s : ℝ) ≤ μ * (v : ℝ) := by
        have hsv : (s : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge
        nlinarith only [hμ1, hsv, hs_pos]
      linarith only [h1, h2, h3]
  have hmain_ge : (n : ℝ) / 4 ≤ (b : ℝ) / (s : ℝ) * (μ * S_tot (μ * (u : ℝ))) +
      (b : ℝ) / (s : ℝ) * (μ * S_tot (μ * (v : ℝ))) := by
    have hfac : (b : ℝ) / (s : ℝ) * (μ * S_tot (μ * (u : ℝ))) +
        (b : ℝ) / (s : ℝ) * (μ * S_tot (μ * (v : ℝ))) =
        (n : ℝ) / (s : ℝ) * (S_tot (μ * (u : ℝ)) + S_tot (μ * (v : ℝ))) := by
      dsimp only [μ]; field_simp [hb_pos.ne', hs_pos.ne']
    rw [hfac]
    have hmul := mul_le_mul_of_nonneg_left hS_sum (by positivity : (0 : ℝ) ≤ (n : ℝ) / (s : ℝ))
    have hrhs : (n : ℝ) / (s : ℝ) * ((s : ℝ) / 4) = (n : ℝ) / 4 := by
      field_simp [hs_pos.ne']
    linarith only [hmul, hrhs]
  have hMu_le : (Mu : ℝ) ≤ 2 * μ * (u : ℝ) := by
    have hlt : (Mu : ℝ) < μ * (u : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 1 ≤ μ * (u : ℝ) := by
      have hu1R : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
      nlinarith only [hμ1, hu1R]
    linarith only [hlt, h1]
  have hMv_le : (Mv : ℝ) ≤ 2 * μ * (v : ℝ) := by
    have hlt : (Mv : ℝ) < μ * (v : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 1 ≤ μ * (v : ℝ) := by
      have hv1R : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
      nlinarith only [hμ1, hv1R]
    linarith only [hlt, h1]
  have hMu_n : Mu ≤ 6 * n + 2 := by
    have hu2b : (u : ℝ) ≤ 2 * (b : ℝ) := by
      have : u ≤ 2 * b := by omega
      exact_mod_cast this
    have h1 : (Mu : ℝ) ≤ 4 * (n : ℝ) := by
      have : μ * (u : ℝ) ≤ 2 * (n : ℝ) := by
        dsimp only [μ]; rw [div_mul_eq_mul_div, div_le_iff₀ hb_pos]
        nlinarith only [hu2b, hn_pos]
      linarith only [hMu_le, this]
    have : Mu ≤ 4 * n := by exact_mod_cast h1
    omega
  have hMv_n : Mv ≤ 6 * n + 2 := by
    have hv2b : (v : ℝ) ≤ 2 * (b : ℝ) := by
      have : v ≤ 2 * b := by omega
      exact_mod_cast this
    have h1 : (Mv : ℝ) ≤ 4 * (n : ℝ) := by
      have : μ * (v : ℝ) ≤ 2 * (n : ℝ) := by
        dsimp only [μ]; rw [div_mul_eq_mul_div, div_le_iff₀ hb_pos]
        nlinarith only [hv2b, hn_pos]
      linarith only [hMv_le, this]
    have : Mv ≤ 4 * n := by exact_mod_cast h1
    omega
  have herr_u := error_divisor_sum_le hMu_n hn3
  have herr_v := error_divisor_sum_le hMv_n hn3
  have herr_tot : ∑ e ∈ Finset.Ico 1 Mu, 3 * (e.divisors.card : ℝ) +
      ∑ e ∈ Finset.Ico 1 Mv, 3 * (e.divisors.card : ℝ) ≤ 48 * μ * (s : ℝ) * L := by
    have huvR : (u : ℝ) + (v : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (by omega : u + v ≤ 2 * s)
    have hMsum : (Mu : ℝ) + (Mv : ℝ) ≤ 4 * μ * (s : ℝ) := by nlinarith only [hMu_le, hMv_le, huvR, hμ1]
    nlinarith only [herr_u, herr_v, hMsum, hL2]
  have herr_eps : 48 * μ * (s : ℝ) * L ≤ ε * (n : ℝ) := by
    have hs4_le : (s : ℝ) ^ 4 ≤ (b : ℝ) ^ 3 := by
      have : s ^ 4 ≤ b ^ 3 := le_trans (Nat.pow_le_pow_left hsQ 4) hQ4_le
      exact_mod_cast this
    have h4 : (48 * μ * (s : ℝ) * L) ^ 4 ≤ (ε * (n : ℝ)) ^ 4 := by
      have hstep1 : (48 * μ * (s : ℝ) * L) ^ 4 =
          48 ^ 4 * (n : ℝ) ^ 4 * L ^ 4 * ((s : ℝ) ^ 4 / (b : ℝ) ^ 4) := by
        dsimp only [μ]; field_simp [hb_pos.ne']
      have hstep2 : (s : ℝ) ^ 4 / (b : ℝ) ^ 4 ≤ 1 / (b : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hb_pos]
        nlinarith only [hs4_le, hb_pos]
      have hstep3 : 1 / (b : ℝ) ≤ 32 * L / (n : ℝ) := by
        rw [div_le_div_iff₀ hb_pos hn_pos]
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 32 * L)).mp hb_big
        linarith
      have hL5 : L ^ 5 ≤ L ^ 8 := by
        have : (1 : ℝ) ≤ L := by linarith only [hL2]
        exact pow_le_pow_right₀ this (by norm_num)
      have hkey : 48 ^ 4 * 32 * (L ^ 5 / (n : ℝ)) ≤ ε ^ 4 := by
        have h1 : L ^ 5 / (n : ℝ) ≤ L ^ 8 / (n : ℝ) := div_le_div_of_nonneg_right hL5 hn_pos.le
        have h3 : (48 : ℝ) ^ 4 * 32 ≤ (10 : ℝ) ^ 24 := by norm_num
        have h4' : 48 ^ 4 * 32 * (L ^ 5 / (n : ℝ)) ≤ (10 : ℝ) ^ 24 * (ε ^ 4 / (10 : ℝ) ^ 24) :=
          mul_le_mul h3 (le_trans h1 hL_small) (by positivity) (by norm_num)
        linarith only [h4']
      have hstep4 : (48 * μ * (s : ℝ) * L) ^ 4 ≤ 48 ^ 4 * 32 * (L ^ 5 / (n : ℝ)) * (n : ℝ) ^ 4 := by
        rw [hstep1]
        have hchain : (s : ℝ) ^ 4 / (b : ℝ) ^ 4 ≤ 32 * L / (n : ℝ) := le_trans hstep2 hstep3
        have hmul := mul_le_mul_of_nonneg_left hchain (by positivity : (0 : ℝ) ≤ 48 ^ 4 * (n : ℝ) ^ 4 * L ^ 4)
        have hrhs : 48 ^ 4 * (n : ℝ) ^ 4 * L ^ 4 * (32 * L / (n : ℝ)) =
            48 ^ 4 * 32 * (L ^ 5 / (n : ℝ)) * (n : ℝ) ^ 4 := by
          field_simp [hn_pos.ne']
        linarith only [hmul, hrhs]
      have hstep5 : 48 ^ 4 * 32 * (L ^ 5 / (n : ℝ)) * (n : ℝ) ^ 4 ≤ ε ^ 4 * (n : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right hkey (by positivity)
      have hrhs : ε ^ 4 * (n : ℝ) ^ 4 = (ε * (n : ℝ)) ^ 4 := by ring
      linarith only [hstep4, hstep5, hrhs]
    by_contra hgt
    push Not at hgt
    have : (ε * (n : ℝ)) ^ 4 < (48 * μ * (s : ℝ) * L) ^ 4 :=
      pow_lt_pow_left₀ hgt (by positivity) (by decide)
    linarith only [h4, this]
  have hcard_union : (SL.card : ℝ) + (SR.card : ℝ) ≤ (elemCount n a b : ℝ) := by
    have h1 : SL.card + SR.card = (SL ∪ SR).card := (Finset.card_union_of_disjoint hdisj_LR).symm
    have h2 : (SL ∪ SR).card ≤ elemCount n a b := Finset.card_le_card htot_sub
    exact_mod_cast (h1 ▸ h2)
  linarith only [hcard_union, hSL_ge, hSR_ge, hmain_ge, herr_tot, herr_eps]

/-- Shared divisor-error bound for Case 3 (`(r + w) * Q < 6 * b`). -/
private lemma case3_divisor_error_le {n b Q r w : ℕ} {ε : ℝ}
    (hn3 : 3 ≤ n) (hb3 : 3 ≤ b) (hbn : b ≤ n) (hQ1 : 1 ≤ Q) (hε : 0 < ε)
    (hb3_le : b ^ 3 ≤ 32 * Q ^ 4) (hrw1 : 1 ≤ r + w) (hrw_Q : (r + w) * Q < 6 * b)
    (hμ_lt : (n : ℝ) / (b : ℝ) < 32 * (Real.log (n : ℝ) + 1))
    (hL_small : (Real.log (n : ℝ) + 1) ^ 8 / (n : ℝ) ≤ ε ^ 4 / (10 : ℝ) ^ 24) :
    ∑ e ∈ Finset.Ico 1 ⌈((n : ℝ) / (b : ℝ)) * ((r + w : ℕ) : ℝ)⌉₊, 3 * (e.divisors.card : ℝ) ≤
      (ε / 2) * (n : ℝ) := by
  set L : ℝ := Real.log (n : ℝ) + 1
  set μ : ℝ := (n : ℝ) / (b : ℝ)
  set M := ⌈μ * ((r + w : ℕ) : ℝ)⌉₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hL2 : 2 ≤ L := by dsimp only [L]; linarith [one_le_log_of_ge_three hn3]
  have hμ1 : 1 ≤ μ := (one_le_div hb_pos).mpr (by exact_mod_cast hbn)
  have hrw4_le : ((r + w : ℕ) : ℝ) ^ 4 ≤ 41472 * (b : ℝ) := by
    have h1 : (r + w) ^ 4 * Q ^ 4 ≤ (6 * b) ^ 4 := by
      have : (r + w) * Q ≤ 6 * b := le_of_lt hrw_Q
      calc (r + w) ^ 4 * Q ^ 4 = ((r + w) * Q) ^ 4 := by ring
        _ ≤ (6 * b) ^ 4 := Nat.pow_le_pow_left this 4
    have h2 : (r + w) ^ 4 * b ^ 3 ≤ 32 * (6 * b) ^ 4 := by
      calc (r + w) ^ 4 * b ^ 3 ≤ (r + w) ^ 4 * (32 * Q ^ 4) := Nat.mul_le_mul_left _ hb3_le
        _ = 32 * ((r + w) ^ 4 * Q ^ 4) := by ring
        _ ≤ 32 * (6 * b) ^ 4 := Nat.mul_le_mul_left 32 h1
    have h3 : (r + w) ^ 4 ≤ 41472 * b := by
      have h4 : (r + w) ^ 4 * b ^ 3 ≤ (41472 * b) * b ^ 3 := by
        calc (r + w) ^ 4 * b ^ 3 ≤ 32 * (6 * b) ^ 4 := h2
          _ = (41472 * b) * b ^ 3 := by ring
      exact Nat.le_of_mul_le_mul_right h4 (by positivity)
    exact_mod_cast h3
  have hM_le : (M : ℝ) ≤ 2 * μ * ((r + w : ℕ) : ℝ) := by
    have hlt : (M : ℝ) < μ * ((r + w : ℕ) : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 1 ≤ μ * ((r + w : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((r + w : ℕ) : ℝ) := by exact_mod_cast hrw1
      nlinarith
    linarith only [hlt, h1]
  have hM_n : M ≤ 6 * n + 2 := by
    have hrw_le_6b : ((r + w : ℕ) : ℝ) ≤ 6 * (b : ℝ) := by
      have : (r + w) * 1 ≤ (r + w) * Q := Nat.mul_le_mul_left _ hQ1
      exact_mod_cast (by omega : r + w ≤ 6 * b)
    have hlt : (M : ℝ) < 6 * (n : ℝ) + 1 := by
      have h1 : μ * ((r + w : ℕ) : ℝ) ≤ 6 * (n : ℝ) := by
        dsimp only [μ]; rw [div_mul_eq_mul_div, div_le_iff₀ hb_pos]; nlinarith
      have h2 : (M : ℝ) < μ * ((r + w : ℕ) : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith only [h1, h2]
    have : M < 6 * n + 1 := by exact_mod_cast hlt
    omega
  have h1 := error_divisor_sum_le hM_n hn3
  have h2 : 12 * (M : ℝ) * L ≤ 24 * μ * ((r + w : ℕ) : ℝ) * L := by
    nlinarith only [hM_le, hL2]
  have h4 : (24 * μ * ((r + w : ℕ) : ℝ) * L) ^ 4 ≤ ((ε / 2) * (n : ℝ)) ^ 4 := by
    have hstep1 : (24 * μ * ((r + w : ℕ) : ℝ) * L) ^ 4 =
        24 ^ 4 * μ ^ 4 * ((r + w : ℕ) : ℝ) ^ 4 * L ^ 4 := by ring
    have hμ4 : μ ^ 4 ≤ (32 * L) ^ 4 := pow_le_pow_left₀ (by linarith only [hμ1]) hμ_lt.le 4
    have hbnR : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hstep2 : (24 * μ * ((r + w : ℕ) : ℝ) * L) ^ 4 ≤
        24 ^ 4 * 32 ^ 4 * 41472 * (L ^ 8 / (n : ℝ)) * (n : ℝ) ^ 4 := by
      rw [hstep1]
      have hmul1 : μ ^ 4 * ((r + w : ℕ) : ℝ) ^ 4 ≤ (32 * L) ^ 4 * (41472 * (b : ℝ)) :=
        mul_le_mul hμ4 hrw4_le (by positivity) (by positivity)
      have hmul2 : (b : ℝ) ≤ (n : ℝ) ^ 3 := by
        calc (b : ℝ) ≤ (n : ℝ) := hbnR
          _ = (n : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn1 (by norm_num)
      have hmul3 : 24 ^ 4 * μ ^ 4 * ((r + w : ℕ) : ℝ) ^ 4 * L ^ 4 ≤
          24 ^ 4 * (32 * L) ^ 4 * (41472 * (n : ℝ) ^ 3) * L ^ 4 := by
        have hA : μ ^ 4 * ((r + w : ℕ) : ℝ) ^ 4 ≤ (32 * L) ^ 4 * (41472 * (n : ℝ) ^ 3) :=
          le_trans hmul1 (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hmul2 (by norm_num)) (by positivity))
        have hB := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 24 ^ 4)
        have hC := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ L ^ 4)
        linarith only [hC]
      have hEq : 24 ^ 4 * (32 * L) ^ 4 * (41472 * (n : ℝ) ^ 3) * L ^ 4 =
          24 ^ 4 * 32 ^ 4 * 41472 * (L ^ 8 / (n : ℝ)) * (n : ℝ) ^ 4 := by
        field_simp [hn_pos.ne']
      linarith only [hmul3, hEq]
    have hconst : (24 : ℝ) ^ 4 * 32 ^ 4 * 41472 * (ε ^ 4 / (10 : ℝ) ^ 24) ≤ (ε / 2) ^ 4 := by
      have hC : (24 : ℝ) ^ 4 * 32 ^ 4 * 41472 * 16 ≤ (10 : ℝ) ^ 24 := by norm_num
      have hEq : (24 : ℝ) ^ 4 * 32 ^ 4 * 41472 * (ε ^ 4 / (10 : ℝ) ^ 24) =
          ((24 : ℝ) ^ 4 * 32 ^ 4 * 41472 * 16 / (10 : ℝ) ^ 24) * (ε / 2) ^ 4 := by ring
      rw [hEq]
      have hrat : (24 : ℝ) ^ 4 * 32 ^ 4 * 41472 * 16 / (10 : ℝ) ^ 24 ≤ 1 :=
        (div_le_one (by norm_num)).mpr hC
      nlinarith [pow_nonneg (show 0 ≤ ε / 2 by linarith only [hε]) 4]
    have hstep3 : 24 ^ 4 * 32 ^ 4 * 41472 * (L ^ 8 / (n : ℝ)) * (n : ℝ) ^ 4 ≤
        (ε / 2) ^ 4 * (n : ℝ) ^ 4 := by
      have hA := mul_le_mul_of_nonneg_left hL_small
        (by norm_num : (0 : ℝ) ≤ (24 : ℝ) ^ 4 * 32 ^ 4 * 41472)
      exact mul_le_mul_of_nonneg_right (le_trans hA hconst) (by positivity)
    have hEq2 : (ε / 2) ^ 4 * (n : ℝ) ^ 4 = ((ε / 2) * (n : ℝ)) ^ 4 := by ring
    linarith only [hstep2, hstep3, hEq2]
  have h3 : 24 * μ * ((r + w : ℕ) : ℝ) * L ≤ (ε / 2) * (n : ℝ) := by
    by_contra hgt
    push Not at hgt
    have : ((ε / 2) * (n : ℝ)) ^ 4 < (24 * μ * ((r + w : ℕ) : ℝ) * L) ^ 4 :=
      pow_lt_pow_left₀ hgt (by positivity) (by decide)
    linarith only [h4, this]
  linarith only [h1, h2, h3]

/-- Case 3R (`r ≥ 1` branch): right endpoint with positive offset `r = (b - 1) h - (a + 1) s`. -/
private lemma elemCount_case_gap_right_pos {n a b Q h s r w : ℕ} {ε : ℝ}
    (hn3 : 3 ≤ n) (hb3 : 3 ≤ b) (hbn : b ≤ n) (hε : 0 < ε)
    (hb3_le : b ^ 3 ≤ 32 * Q ^ 4)
    (hμ_lt : (n : ℝ) / (b : ℝ) < 32 * (Real.log (n : ℝ) + 1))
    (hL_small2 : (Real.log (n : ℝ) + 1) ^ 8 / (n : ℝ) ≤ ε ^ 2 / (10 : ℝ) ^ 20)
    (hs1 : 1 ≤ s) (hh1 : 1 ≤ h) (hhs_le : h ≤ s) (hcop_hs : Nat.Coprime h s)
    (hr1 : 1 ≤ r) (hw_ge_s : s ≤ w) (hr_def : r + (a + 1) * s = (b - 1) * h)
    (hrw_pos_nat : a * s + (r + w) = b * h) (hrw_Q : (r + w) * Q < 6 * b)
    (herr_div_eps : ∑ e ∈ Finset.Ico 1 ⌈((n : ℝ) / (b : ℝ)) * ((r + w : ℕ) : ℝ)⌉₊,
      3 * (e.divisors.card : ℝ) ≤ (ε / 2) * (n : ℝ)) :
    (1 / 4 - ε) * (n : ℝ) ≤ (elemCount n a b : ℝ) := by
  set L : ℝ := Real.log (n : ℝ) + 1
  set μ : ℝ := (n : ℝ) / (b : ℝ)
  set M := ⌈μ * ((r + w : ℕ) : ℝ)⌉₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hrw_pos : (0 : ℝ) < ((r + w : ℕ) : ℝ) := by positivity
  have hL2 : 2 ≤ L := by dsimp only [L]; linarith [one_le_log_of_ge_three hn3]
  have hμ1 : 1 ≤ μ := (one_le_div hb_pos).mpr (by exact_mod_cast hbn)
  let Sset := (Finset.Ico 1 M).biUnion
    (fun e => detLeftSet h s e n
      ((b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ))
      (((b - 1 : ℕ) : ℝ) * (e : ℝ) / (r : ℝ)))
  have hS_sub : Sset ⊆ (fareyFinset n).filter (fun p =>
      ((a : ℚ) / (b : ℚ)) < fareyVal p ∧
      fareyVal p < (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ))) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨e, _he, hp'⟩
    simp only [detLeftSet, Finset.mem_filter] at hp'
    have hbe_lt : b * e < (r + w) * p.2 := by
      have h1 : (b : ℝ) * (e : ℝ) < ((r + w : ℕ) : ℝ) * (p.2 : ℝ) := by
        have := (div_lt_iff₀ hrw_pos).mp hp'.2.2.1; linarith
      exact_mod_cast h1
    have hq_lt : r * p.2 < (b - 1) * e := by
      have h1 : (r : ℝ) * (p.2 : ℝ) < ((b - 1 : ℕ) : ℝ) * (e : ℝ) := by
        have := (lt_div_iff₀ hr_pos).mp hp'.2.2.2; linarith
      exact_mod_cast h1
    have hp2_pos : 0 < p.2 := by
      have := (mem_fareyFinset.mp hp'.1).1; omega
    have hdet : h * p.2 = s * p.1 + e := hp'.2.1
    have hcross1 : a * p.2 < p.1 * b := by
      nlinarith only [hrw_pos_nat, hdet, hbe_lt, hs1]
    have hcross2 : p.1 * (b - 1) < (a + 1) * p.2 := by
      nlinarith only [hr_def, hdet, hq_lt, hs1]
    refine Finset.mem_filter.mpr ⟨hp'.1, ?_, ?_⟩
    · unfold fareyVal
      have h1 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
      have h2 : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hp2_pos
      rw [div_lt_div_iff₀ h1 h2]; exact_mod_cast hcross1
    · unfold fareyVal
      have h1 : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hp2_pos
      have h2 : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
      rw [div_lt_div_iff₀ h1 h2]; exact_mod_cast hcross2
  have hS_card : Sset.card = ∑ e ∈ Finset.Ico 1 M,
      (detLeftSet h s e n
        ((b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ))
        (((b - 1 : ℕ) : ℝ) * (e : ℝ) / (r : ℝ))).card := by
    apply Finset.card_biUnion
    intro e₁ _ e₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [detLeftSet, Finset.mem_filter] at hp1 hp2
    omega
  have hS_ge : (b : ℝ) / (s : ℝ) *
      (∑ e ∈ Finset.Ico 1 M,
        max (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 *
          ((Nat.totient e : ℝ) / (e : ℝ))) -
      (b : ℝ) / (s : ℝ) * (∑ e ∈ Finset.Ico 1 M, (e : ℝ) / ((b : ℝ) * (r : ℝ))) -
      ∑ e ∈ Finset.Ico 1 M, 3 * (e.divisors.card : ℝ) ≤ (Sset.card : ℝ) := by
    rw [hS_card, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
    have hL_ge : (e : ℝ) / (h : ℝ) ≤ (b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ) := by
      have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
      rw [div_le_div_iff₀ hh_pos hrw_pos]
      have : ((r + w : ℕ) : ℝ) ≤ (b : ℝ) * (h : ℝ) := by exact_mod_cast (by omega : r + w ≤ b * h)
      nlinarith only [this, Nat.cast_nonneg (α := ℝ) e]
    have hdet := detLeftSet_card_ge (n := n)
      (U := ((b - 1 : ℕ) : ℝ) * (e : ℝ) / (r : ℝ)) hs1 hh1 hhs_le hcop_hs he1 hL_ge
    have hcast_b : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ b)
    have hscale : (b : ℝ) / (s : ℝ) *
        (max (min μ ((e : ℝ) / (r : ℝ) - (e : ℝ) / ((b : ℝ) * (r : ℝ))) -
          (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 * ((Nat.totient e : ℝ) / (e : ℝ))) =
        max (min (n : ℝ) (((b - 1 : ℕ) : ℝ) * (e : ℝ) / (r : ℝ)) -
          (b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 / (s : ℝ) *
          ((Nat.totient e : ℝ) / (e : ℝ)) := by
      have hUeq : (b : ℝ) * ((e : ℝ) / (r : ℝ) - (e : ℝ) / ((b : ℝ) * (r : ℝ))) =
          ((b - 1 : ℕ) : ℝ) * (e : ℝ) / (r : ℝ) := by
        rw [hcast_b]; field_simp [hb_pos.ne', hr_pos.ne']
      have hmin : (b : ℝ) * min μ ((e : ℝ) / (r : ℝ) - (e : ℝ) / ((b : ℝ) * (r : ℝ))) =
          min (n : ℝ) (((b - 1 : ℕ) : ℝ) * (e : ℝ) / (r : ℝ)) := by
        rw [mul_min_of_nonneg _ _ hb_pos.le, hUeq]
        congr 1; dsimp only [μ]; field_simp [hb_pos.ne']
      have hmax : (b : ℝ) *
          max (min μ ((e : ℝ) / (r : ℝ) - (e : ℝ) / ((b : ℝ) * (r : ℝ))) -
            (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 =
          max (min (n : ℝ) (((b - 1 : ℕ) : ℝ) * (e : ℝ) / (r : ℝ)) -
            (b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 := by
        rw [mul_max_of_nonneg _ _ hb_pos.le, mul_zero, mul_sub, hmin]
        congr 1; ring
      calc _ = ((b : ℝ) * max (min μ ((e : ℝ) / (r : ℝ) - (e : ℝ) / ((b : ℝ) * (r : ℝ))) -
              (e : ℝ) / ((r + w : ℕ) : ℝ)) 0) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by ring
        _ = _ := by rw [hmax]
    have hlip := max_min_sub_lip (a := μ) (c := (e : ℝ) / (r : ℝ))
      (d := (e : ℝ) / ((r + w : ℕ) : ℝ)) (δ := (e : ℝ) / ((b : ℝ) * (r : ℝ))) (by positivity)
    have hphi_le : (Nat.totient e : ℝ) / (e : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.totient_le e
    have hlip_mul : max (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 *
          ((Nat.totient e : ℝ) / (e : ℝ)) - (e : ℝ) / ((b : ℝ) * (r : ℝ)) ≤
        max (min μ ((e : ℝ) / (r : ℝ) - (e : ℝ) / ((b : ℝ) * (r : ℝ))) -
          (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 * ((Nat.totient e : ℝ) / (e : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hlip (by positivity : (0 : ℝ) ≤ (Nat.totient e : ℝ) / (e : ℝ))
      have h2 : (e : ℝ) / ((b : ℝ) * (r : ℝ)) * ((Nat.totient e : ℝ) / (e : ℝ)) ≤
          (e : ℝ) / ((b : ℝ) * (r : ℝ)) := by
        calc _ ≤ (e : ℝ) / ((b : ℝ) * (r : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hphi_le (by positivity)
          _ = _ := mul_one _
      linarith only [h1, h2]
    have hlip_sc := mul_le_mul_of_nonneg_left hlip_mul (by positivity : (0 : ℝ) ≤ (b : ℝ) / (s : ℝ))
    linarith only [hdet, hscale, hlip_sc]
  have hpert_eps : (b : ℝ) / (s : ℝ) * (∑ e ∈ Finset.Ico 1 M, (e : ℝ) / ((b : ℝ) * (r : ℝ))) ≤
      (ε / 2) * (n : ℝ) := by
    have hrw4_le : ((r + w : ℕ) : ℝ) ^ 4 ≤ 41472 * (b : ℝ) := by
      have h1 : (r + w) ^ 4 * Q ^ 4 ≤ (6 * b) ^ 4 := by
        have : (r + w) * Q ≤ 6 * b := le_of_lt hrw_Q
        calc (r + w) ^ 4 * Q ^ 4 = ((r + w) * Q) ^ 4 := by ring
          _ ≤ (6 * b) ^ 4 := Nat.pow_le_pow_left this 4
      have h2 : (r + w) ^ 4 * b ^ 3 ≤ 32 * (6 * b) ^ 4 := by
        calc (r + w) ^ 4 * b ^ 3 ≤ (r + w) ^ 4 * (32 * Q ^ 4) := Nat.mul_le_mul_left _ hb3_le
          _ = 32 * ((r + w) ^ 4 * Q ^ 4) := by ring
          _ ≤ 32 * (6 * b) ^ 4 := Nat.mul_le_mul_left 32 h1
      have h3 : (r + w) ^ 4 ≤ 41472 * b := by
        have h4 : (r + w) ^ 4 * b ^ 3 ≤ (41472 * b) * b ^ 3 := by
          calc (r + w) ^ 4 * b ^ 3 ≤ 32 * (6 * b) ^ 4 := h2
            _ = (41472 * b) * b ^ 3 := by ring
        exact Nat.le_of_mul_le_mul_right h4 (by positivity)
      exact_mod_cast h3
    have hM_le : (M : ℝ) ≤ 2 * μ * ((r + w : ℕ) : ℝ) := by
      have hlt : (M : ℝ) < μ * ((r + w : ℕ) : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : 1 ≤ μ * ((r + w : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((r + w : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + w)
        nlinarith only [hμ1, this]
      linarith only [hlt, h1]
    have hsum_le : ∑ e ∈ Finset.Ico 1 M, (e : ℝ) / ((b : ℝ) * (r : ℝ)) ≤
        (M : ℝ) ^ 2 / ((b : ℝ) * (r : ℝ)) := by
      calc ∑ e ∈ Finset.Ico 1 M, (e : ℝ) / ((b : ℝ) * (r : ℝ))
          ≤ ∑ _e ∈ Finset.Ico 1 M, (M : ℝ) / ((b : ℝ) * (r : ℝ)) := by
            refine Finset.sum_le_sum fun e he => ?_
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast le_of_lt (Finset.mem_Ico.mp he).2
        _ = ((M - 1 : ℕ) : ℝ) * ((M : ℝ) / ((b : ℝ) * (r : ℝ))) := by
            simp [Nat.card_Ico]
        _ ≤ (M : ℝ) * ((M : ℝ) / ((b : ℝ) * (r : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Nat.sub_le M 1
        _ = (M : ℝ) ^ 2 / ((b : ℝ) * (r : ℝ)) := by ring
    have hpert1 : (b : ℝ) / (s : ℝ) * (∑ e ∈ Finset.Ico 1 M, (e : ℝ) / ((b : ℝ) * (r : ℝ))) ≤
        (M : ℝ) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (b : ℝ) / (s : ℝ))
      have h2 : (b : ℝ) / (s : ℝ) * ((M : ℝ) ^ 2 / ((b : ℝ) * (r : ℝ))) =
          (M : ℝ) ^ 2 / ((s : ℝ) * (r : ℝ)) := by
        field_simp [hb_pos.ne', hs_pos.ne', hr_pos.ne']
      have h3 : (M : ℝ) ^ 2 / ((s : ℝ) * (r : ℝ)) ≤ (M : ℝ) ^ 2 := by
        apply div_le_self (sq_nonneg _)
        have h1' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        have h2' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        nlinarith only [h1', h2']
      linarith only [h1, h2, h3]
    have hM2 : (M : ℝ) ^ 2 ≤ 4 * μ ^ 2 * ((r + w : ℕ) : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2
      linarith only [h]
    have hsq : (4 * μ ^ 2 * ((r + w : ℕ) : ℝ) ^ 2) ^ 2 ≤ ((ε / 2) * (n : ℝ)) ^ 2 := by
      have hL4 : L ^ 4 ≤ L ^ 8 := by
        have : (1 : ℝ) ≤ L := by linarith only [hL2]
        exact pow_le_pow_right₀ this (by norm_num)
      have hμ4 : μ ^ 4 ≤ (32 * L) ^ 4 := pow_le_pow_left₀ (by linarith only [hμ1]) hμ_lt.le 4
      have hbnR : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
      have hstep1 : (4 * μ ^ 2 * ((r + w : ℕ) : ℝ) ^ 2) ^ 2 =
          16 * μ ^ 4 * ((r + w : ℕ) : ℝ) ^ 4 := by ring
      have hstep2 : 16 * μ ^ 4 * ((r + w : ℕ) : ℝ) ^ 4 ≤
          16 * 32 ^ 4 * 41472 * (L ^ 8 / (n : ℝ)) * (n : ℝ) ^ 2 := by
        have hA : μ ^ 4 * ((r + w : ℕ) : ℝ) ^ 4 ≤ (32 * L) ^ 4 * (41472 * (n : ℝ)) :=
          mul_le_mul hμ4 (le_trans hrw4_le (mul_le_mul_of_nonneg_left hbnR (by norm_num)))
            (by positivity) (by positivity)
        have hB := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 16)
        have hC : 16 * ((32 * L) ^ 4 * (41472 * (n : ℝ))) =
            16 * 32 ^ 4 * 41472 * L ^ 4 * (n : ℝ) := by ring
        have hD : 16 * 32 ^ 4 * 41472 * L ^ 4 * (n : ℝ) ≤
            16 * 32 ^ 4 * 41472 * L ^ 8 * (n : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hn_pos.le
          exact mul_le_mul_of_nonneg_left hL4 (by norm_num)
        have hE : 16 * 32 ^ 4 * 41472 * L ^ 8 * (n : ℝ) =
            16 * 32 ^ 4 * 41472 * (L ^ 8 / (n : ℝ)) * (n : ℝ) ^ 2 := by
          field_simp [hn_pos.ne']
        linarith only [hB, hC, hD, hE]
      have hconst : (16 : ℝ) * 32 ^ 4 * 41472 * (ε ^ 2 / (10 : ℝ) ^ 20) ≤ (ε / 2) ^ 2 := by
        have hC : (16 : ℝ) * 32 ^ 4 * 41472 * 4 ≤ (10 : ℝ) ^ 20 := by norm_num
        have hEq : (16 : ℝ) * 32 ^ 4 * 41472 * (ε ^ 2 / (10 : ℝ) ^ 20) =
            ((16 : ℝ) * 32 ^ 4 * 41472 * 4 / (10 : ℝ) ^ 20) * (ε / 2) ^ 2 := by ring
        rw [hEq]
        have hrat : (16 : ℝ) * 32 ^ 4 * 41472 * 4 / (10 : ℝ) ^ 20 ≤ 1 :=
          (div_le_one (by norm_num)).mpr hC
        nlinarith only [hrat, sq_nonneg (ε / 2)]
      have hstep3 : 16 * 32 ^ 4 * 41472 * (L ^ 8 / (n : ℝ)) * (n : ℝ) ^ 2 ≤
          (ε / 2) ^ 2 * (n : ℝ) ^ 2 := by
        have hA := mul_le_mul_of_nonneg_left hL_small2
          (by norm_num : (0 : ℝ) ≤ (16 : ℝ) * 32 ^ 4 * 41472)
        exact mul_le_mul_of_nonneg_right (le_trans hA hconst) (sq_nonneg _)
      have hEq2 : (ε / 2) ^ 2 * (n : ℝ) ^ 2 = ((ε / 2) * (n : ℝ)) ^ 2 := by ring
      linarith only [hstep1, hstep2, hstep3, hEq2]
    have h4 : 4 * μ ^ 2 * ((r + w : ℕ) : ℝ) ^ 2 ≤ (ε / 2) * (n : ℝ) := by
      by_contra hgt
      push Not at hgt
      have : ((ε / 2) * (n : ℝ)) ^ 2 < (4 * μ ^ 2 * ((r + w : ℕ) : ℝ) ^ 2) ^ 2 :=
        pow_lt_pow_left₀ hgt (by positivity) (by decide)
      linarith only [hsq, this]
    linarith only [hpert1, hM2, h4]
  have hmain : (n : ℝ) / 4 ≤ (b : ℝ) / (s : ℝ) *
      (∑ e ∈ Finset.Ico 1 M,
        max (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 *
          ((Nat.totient e : ℝ) / (e : ℝ))) := by
    have hB := B_sum_ge hμ1 hr1 (by omega : 1 ≤ w)
    have h1 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ (b : ℝ) / (s : ℝ))
    have h2 : (n : ℝ) / 4 ≤ (b : ℝ) / (s : ℝ) * (μ ^ 2 * (w : ℝ) / 4) := by
      have hs_le : (s : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_ge_s
      have hEq : (b : ℝ) / (s : ℝ) * (μ ^ 2 * (w : ℝ) / 4) =
          (n : ℝ) / 4 * (μ * ((w : ℝ) / (s : ℝ))) := by
        dsimp only [μ]; field_simp [hb_pos.ne', hs_pos.ne']
      rw [hEq]
      have hge1 : 1 ≤ μ * ((w : ℝ) / (s : ℝ)) := by
        have h1' : 1 ≤ (w : ℝ) / (s : ℝ) := (one_le_div hs_pos).mpr hs_le
        nlinarith only [hμ1, h1']
      nlinarith only [hge1, hn_pos]
    linarith only [h1, h2]
  have hcard_le : (Sset.card : ℝ) ≤ (elemCount n a b : ℝ) := by
    exact_mod_cast (Finset.card_le_card hS_sub)
  have herr_M : ∑ e ∈ Finset.Ico 1 M, 3 * (e.divisors.card : ℝ) ≤ (ε / 2) * (n : ℝ) :=
    herr_div_eps
  linarith only [hcard_le, hS_ge, hmain, hpert_eps, herr_M]

/-- Case 3R: Enclosing Farey gap `[h₁/s₁, h₂/s₂]` with smaller denominator on the right (`s₂ ≤ s₁`). -/
private lemma elemCount_case_gap_right {n a b Q h₁ s₁ h s : ℕ} {ε : ℝ}
    (hn3 : 3 ≤ n) (hb3 : 3 ≤ b) (hbn : b ≤ n) (hQ1 : 1 ≤ Q) (hε : 0 < ε)
    (hb3_le : b ^ 3 ≤ 32 * Q ^ 4)
    (hμ_lt : (n : ℝ) / (b : ℝ) < 32 * (Real.log (n : ℝ) + 1))
    (hL_small4 : (Real.log (n : ℝ) + 1) ^ 8 / (n : ℝ) ≤ ε ^ 4 / (10 : ℝ) ^ 24)
    (hL_small2 : (Real.log (n : ℝ) + 1) ^ 8 / (n : ℝ) ≤ ε ^ 2 / (10 : ℝ) ^ 20)
    (hs1 : 1 ≤ s) (hhs_le : h ≤ s) (hcop_hs : Nat.Coprime h s) (hs0_pos : 1 ≤ s₁)
    (hαβ : ((a : ℚ) / (b : ℚ)) < (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ)))
    (hp1_le : fareyVal (h₁, s₁) ≤ ((a : ℚ) / (b : ℚ)))
    (hp2_ge : (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ)) ≤ fareyVal (h, s))
    (hdet_gap : h * s₁ = h₁ * s + 1) (hQ_lt_sum : Q < s₁ + s)
    (hs1s2_lt : s₁ * s < b) (hside : s ≤ s₁) :
    (1 / 4 - ε) * (n : ℝ) ≤ (elemCount n a b : ℝ) := by
  set L : ℝ := Real.log (n : ℝ) + 1
  set μ : ℝ := (n : ℝ) / (b : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hμ1 : 1 ≤ μ := (one_le_div hb_pos).mpr (by exact_mod_cast hbn)
  have hQ_lt_2s0 : Q < 2 * s₁ := by omega
  have hs_Q : s * Q < 2 * b := by nlinarith only [hQ_lt_2s0, hs1s2_lt, hs1]
  have hh1 : 1 ≤ h := by
    by_contra h0
    have : h = 0 := by omega
    have hval : fareyVal (h, s) = 0 := by unfold fareyVal; rw [this]; simp
    have hpos : (0 : ℚ) < (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ)) :=
      div_pos (by positivity) (by exact_mod_cast (by omega : 0 < b - 1))
    linarith only [hp2_ge, hval, hpos]
  have hr_nn : (a + 1) * s ≤ (b - 1) * h := by
    unfold fareyVal at hp2_ge
    have h1 : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
    have h2 : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (by omega : 0 < s)
    rw [div_le_div_iff₀ h1 h2] at hp2_ge
    have : (a + 1) * s ≤ h * (b - 1) := by exact_mod_cast hp2_ge
    linarith
  set r := (b - 1) * h - (a + 1) * s
  set w := s + h
  have hw_ge2 : 2 ≤ w := by omega
  have hw_ge_s : s ≤ w := by omega
  have hrw_pos_nat : a * s + (r + w) = b * h := by
    have hbh : b * h = (b - 1) * h + h := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ b)
      nlinarith only [this]
    have has1 : (a + 1) * s = a * s + s := by ring
    dsimp only [r, w]
    omega
  have hr_Q : r * Q < 2 * b := by
    have hgap_r : r * s₁ ≤ b - 1 := by
      have h1 : fareyVal (h, s) - (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ)) ≤
          fareyVal (h, s) - fareyVal (h₁, s₁) := by linarith only [hp1_le, hαβ]
      have hLHS : fareyVal (h, s) - (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ)) =
          (r : ℚ) / (((b - 1 : ℕ) * s : ℕ) : ℚ) := by
        unfold fareyVal
        have hsQ : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
        have hb1Q : ((b - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : b - 1 ≠ 0)
        rw [div_sub_div _ _ hsQ hb1Q]
        have hrQ : (r : ℚ) = (h : ℚ) * ((b - 1 : ℕ) : ℚ) - (s : ℚ) * ((a + 1 : ℕ) : ℚ) := by
          have : ((r + (a + 1) * s : ℕ) : ℚ) = (((b - 1) * h : ℕ) : ℚ) := by
            exact_mod_cast (by omega : r + (a + 1) * s = (b - 1) * h)
          push_cast at this ⊢; linarith
        rw [hrQ]; push_cast; ring
      have hRHS : fareyVal (h, s) - fareyVal (h₁, s₁) = (1 : ℚ) / ((s₁ * s : ℕ) : ℚ) := by
        unfold fareyVal
        have hsQ : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
        have hs0Q : (s₁ : ℚ) ≠ 0 := by exact_mod_cast (by omega : s₁ ≠ 0)
        rw [div_sub_div _ _ hsQ hs0Q]
        have hdetQ : (h : ℚ) * (s₁ : ℚ) - (s : ℚ) * (h₁ : ℚ) = 1 := by
          have : ((h * s₁ : ℕ) : ℚ) = ((h₁ * s + 1 : ℕ) : ℚ) := by exact_mod_cast hdet_gap
          push_cast at this; linarith
        rw [hdetQ]; push_cast; ring
      rw [hLHS, hRHS] at h1
      have hd1 : (0 : ℚ) < (((b - 1 : ℕ) * s : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_pos (by omega : 0 < b - 1) (by omega : 0 < s))
      have hd2 : (0 : ℚ) < ((s₁ * s : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_pos (by omega : 0 < s₁) (by omega : 0 < s))
      rw [div_le_div_iff₀ hd1 hd2, one_mul] at h1
      have hnat : r * (s₁ * s) ≤ (b - 1) * s := by exact_mod_cast h1
      exact Nat.le_of_mul_le_mul_right (by linarith : r * s₁ * s ≤ (b - 1) * s) (by omega)
    have hrQ_le : r * Q ≤ r * (2 * s₁) := Nat.mul_le_mul_left r (le_of_lt hQ_lt_2s0)
    have h2b : 2 * (b - 1) < 2 * b := by omega
    nlinarith only [hrQ_le, hgap_r, h2b]
  have hrw_Q : (r + w) * Q < 6 * b := by
    have hw_le : w ≤ 2 * s := by omega
    nlinarith only [hr_Q, hs_Q, hw_le]
  set M := ⌈μ * ((r + w : ℕ) : ℝ)⌉₊
  have herr_div_eps := case3_divisor_error_le hn3 hb3 hbn hQ1 hε hb3_le (by omega) hrw_Q hμ_lt hL_small4
  by_cases hr0 : r = 0
  · have hUeq : (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ)) = fareyVal (h, s) := by
      unfold fareyVal
      have hb1Q : ((b - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : b - 1 ≠ 0)
      have hsQ : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
      rw [div_eq_div_iff hb1Q hsQ]
      have heq_nat : (a + 1) * s = h * (b - 1) := by
        have : (a + 1) * s = (b - 1) * h := by omega
        linarith
      exact_mod_cast heq_nat
    let Sset := (Finset.Ico 1 M).biUnion
      (fun e => detLeftSet h s e n ((b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ)) ((n : ℝ) + 1))
    have hS_sub : Sset ⊆ (fareyFinset n).filter (fun p =>
        ((a : ℚ) / (b : ℚ)) < fareyVal p ∧
        fareyVal p < (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ))) := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨e, he, hp'⟩
      simp only [detLeftSet, Finset.mem_filter] at hp'
      have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
      have hrw_pos : (0 : ℝ) < ((r + w : ℕ) : ℝ) := by positivity
      have hbe_lt : b * e < (r + w) * p.2 := by
        have h1 : (b : ℝ) * (e : ℝ) < ((r + w : ℕ) : ℝ) * (p.2 : ℝ) := by
          have := (div_lt_iff₀ hrw_pos).mp hp'.2.2.1; linarith
        exact_mod_cast h1
      have hp2_pos : 0 < p.2 := by
        have := (mem_fareyFinset.mp hp'.1).1; omega
      have hdet : h * p.2 = s * p.1 + e := hp'.2.1
      have hcross1 : a * p.2 < p.1 * b := by
        nlinarith only [hrw_pos_nat, hdet, hbe_lt, hs1]
      have hcross2 : p.1 * s < h * p.2 := by nlinarith only [hdet, he1]
      refine Finset.mem_filter.mpr ⟨hp'.1, ?_, ?_⟩
      · unfold fareyVal
        have h1 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
        have h2 : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hp2_pos
        rw [div_lt_div_iff₀ h1 h2]; exact_mod_cast hcross1
      · rw [hUeq]; unfold fareyVal
        have h1 : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hp2_pos
        have h2 : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (by omega : 0 < s)
        rw [div_lt_div_iff₀ h1 h2]; exact_mod_cast hcross2
    have hS_card : Sset.card = ∑ e ∈ Finset.Ico 1 M,
        (detLeftSet h s e n ((b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ)) ((n : ℝ) + 1)).card := by
      apply Finset.card_biUnion
      intro e₁ _ e₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [detLeftSet, Finset.mem_filter] at hp1 hp2
      omega
    have hS_ge : (b : ℝ) / (s : ℝ) * (μ * S_tot (μ * ((r + w : ℕ) : ℝ))) -
        ∑ e ∈ Finset.Ico 1 M, 3 * (e.divisors.card : ℝ) ≤ (Sset.card : ℝ) := by
      rw [hS_card, Nat.cast_sum, ← T_sum_eq (by linarith only [hμ1]) (by omega : 1 ≤ r + w),
          Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun e he => ?_
      have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
      have hrw_pos : (0 : ℝ) < ((r + w : ℕ) : ℝ) := by positivity
      have hL_ge : (e : ℝ) / (h : ℝ) ≤ (b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ) := by
        have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
        rw [div_le_div_iff₀ hh_pos hrw_pos]
        have : ((r + w : ℕ) : ℝ) ≤ (b : ℝ) * (h : ℝ) := by exact_mod_cast (by omega : r + w ≤ b * h)
        nlinarith only [this, Nat.cast_nonneg (α := ℝ) e]
      have hdet := detLeftSet_card_ge (n := n) (U := (n : ℝ) + 1) hs1 hh1 hhs_le hcop_hs he1 hL_ge
      have hmin : min (n : ℝ) ((n : ℝ) + 1) = (n : ℝ) := min_eq_left (by linarith)
      rw [hmin] at hdet
      have hscale : (b : ℝ) / (s : ℝ) *
          (max (μ - (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 * ((Nat.totient e : ℝ) / (e : ℝ))) =
          max ((n : ℝ) - (b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 / (s : ℝ) *
          ((Nat.totient e : ℝ) / (e : ℝ)) := by
        have hEq : (b : ℝ) * (μ - (e : ℝ) / ((r + w : ℕ) : ℝ)) =
            (n : ℝ) - (b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ) := by
          dsimp only [μ]; field_simp [hb_pos.ne', hrw_pos.ne']
        have hmax : (b : ℝ) * max (μ - (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 =
            max ((n : ℝ) - (b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 := by
          rw [mul_max_of_nonneg _ _ hb_pos.le, mul_zero, hEq]
        calc _ = ((b : ℝ) * max (μ - (e : ℝ) / ((r + w : ℕ) : ℝ)) 0) / (s : ℝ) *
              ((Nat.totient e : ℝ) / (e : ℝ)) := by ring
          _ = _ := by rw [hmax]
      linarith only [hdet, hscale]
    have hmain : (n : ℝ) / 4 ≤ (b : ℝ) / (s : ℝ) * (μ * S_tot (μ * ((r + w : ℕ) : ℝ))) := by
      have hge2 : 2 ≤ μ * ((r + w : ℕ) : ℝ) := by
        have h2' : (2 : ℝ) ≤ ((r + w : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ r + w)
        nlinarith only [hμ1, h2']
      have hSq := S_ge_quarter hge2
      have h1 : (b : ℝ) / (s : ℝ) * (μ * (μ * ((r + w : ℕ) : ℝ) / 4)) ≤
          (b : ℝ) / (s : ℝ) * (μ * S_tot (μ * ((r + w : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSq (by positivity)) (by positivity)
      have h2 : (n : ℝ) / 4 ≤ (b : ℝ) / (s : ℝ) * (μ * (μ * ((r + w : ℕ) : ℝ) / 4)) := by
        have hs_le : (s : ℝ) ≤ ((r + w : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ r + w)
        have hEq : (b : ℝ) / (s : ℝ) * (μ * (μ * ((r + w : ℕ) : ℝ) / 4)) =
            (n : ℝ) / 4 * (μ * (((r + w : ℕ) : ℝ) / (s : ℝ))) := by
          dsimp only [μ]; field_simp [hb_pos.ne', hs_pos.ne']
        rw [hEq]
        have hge1 : 1 ≤ μ * (((r + w : ℕ) : ℝ) / (s : ℝ)) := by
          have h1' : 1 ≤ ((r + w : ℕ) : ℝ) / (s : ℝ) := (one_le_div hs_pos).mpr hs_le
          nlinarith only [hμ1, h1']
        nlinarith only [hge1, hn_pos]
      linarith only [h1, h2]
    have hcard_le : (Sset.card : ℝ) ≤ (elemCount n a b : ℝ) := by
      exact_mod_cast (Finset.card_le_card hS_sub)
    have herr_M : ∑ e ∈ Finset.Ico 1 M, 3 * (e.divisors.card : ℝ) ≤ (ε / 2) * (n : ℝ) :=
      herr_div_eps
    nlinarith only [hcard_le, hS_ge, hmain, herr_M, hε, hn_pos]
  · exact elemCount_case_gap_right_pos hn3 hb3 hbn hε hb3_le hμ_lt hL_small2
      hs1 hh1 hhs_le hcop_hs (by omega) hw_ge_s (by omega) hrw_pos_nat hrw_Q herr_div_eps

/-- Case 3L (`r ≥ 1` branch): left endpoint with positive offset `r = a * s - b * h`. -/
private lemma elemCount_case_gap_left_pos {n a b h s r w : ℕ} {ε : ℝ}
    (hb3 : 3 ≤ b) (hbn : b ≤ n) (hε : 0 < ε)
    (hs1 : 1 ≤ s) (hhs_lt : h < s) (hcop_hs : Nat.Coprime h s)
    (hr1 : 1 ≤ r) (hw_ge_s : s ≤ w) (hr_def : r + b * h = a * s)
    (hrw_pos_nat : (b - 1) * h + (r + w) = (a + 1) * s)
    (hrw_le_sh : r + w ≤ b * (s - h))
    (herr_div_eps : ∑ e ∈ Finset.Ico 1 ⌈((n : ℝ) / (b : ℝ)) * ((r + w : ℕ) : ℝ)⌉₊,
      3 * (e.divisors.card : ℝ) ≤ (ε / 2) * (n : ℝ)) :
    (1 / 4 - ε) * (n : ℝ) ≤ (elemCount n a b : ℝ) := by
  set μ : ℝ := (n : ℝ) / (b : ℝ)
  set M := ⌈μ * ((r + w : ℕ) : ℝ)⌉₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hrw_pos : (0 : ℝ) < ((r + w : ℕ) : ℝ) := by positivity
  have hsh_pos : (0 : ℝ) < ((s - h : ℕ) : ℝ) := by
    have : 1 ≤ s - h := by omega
    positivity
  have hμ1 : 1 ≤ μ := (one_le_div hb_pos).mpr (by exact_mod_cast hbn)
  let Sset := (Finset.Ico 1 M).biUnion
    (fun e => detRightSet h s e n
      ((b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ))
      ((b : ℝ) * (e : ℝ) / (r : ℝ)))
  have hS_sub : Sset ⊆ (fareyFinset n).filter (fun p =>
      ((a : ℚ) / (b : ℚ)) < fareyVal p ∧
      fareyVal p < (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ))) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨e, _he, hp'⟩
    simp only [detRightSet, Finset.mem_filter] at hp'
    have hbe_lt : b * e < (r + w) * p.2 := by
      have h1 : (b : ℝ) * (e : ℝ) < ((r + w : ℕ) : ℝ) * (p.2 : ℝ) := by
        have := (div_lt_iff₀ hrw_pos).mp hp'.2.2.1; linarith
      exact_mod_cast h1
    have hq_lt : r * p.2 < b * e := by
      have h1 : (r : ℝ) * (p.2 : ℝ) < (b : ℝ) * (e : ℝ) := by
        have := (lt_div_iff₀ hr_pos).mp hp'.2.2.2; linarith
      exact_mod_cast h1
    have hp2_pos : 0 < p.2 := by
      have := (mem_fareyFinset.mp hp'.1).1; omega
    have hdet : s * p.1 = h * p.2 + e := hp'.2.1
    have hcross1 : a * p.2 < p.1 * b := by
      nlinarith only [hr_def, hdet, hq_lt, hs1]
    have hcross2 : p.1 * (b - 1) < (a + 1) * p.2 := by
      have hbe' : (b - 1) * e < (r + w) * p.2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_right e (Nat.sub_le b 1)) hbe_lt
      nlinarith only [hrw_pos_nat, hdet, hbe', hs1]
    refine Finset.mem_filter.mpr ⟨hp'.1, ?_, ?_⟩
    · unfold fareyVal
      have h1 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
      have h2 : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hp2_pos
      rw [div_lt_div_iff₀ h1 h2]; exact_mod_cast hcross1
    · unfold fareyVal
      have h1 : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hp2_pos
      have h2 : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
      rw [div_lt_div_iff₀ h1 h2]; exact_mod_cast hcross2
  have hS_card : Sset.card = ∑ e ∈ Finset.Ico 1 M,
      (detRightSet h s e n
        ((b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ))
        ((b : ℝ) * (e : ℝ) / (r : ℝ))).card := by
    apply Finset.card_biUnion
    intro e₁ _ e₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [detRightSet, Finset.mem_filter] at hp1 hp2
    omega
  have hS_ge : (b : ℝ) / (s : ℝ) *
      (∑ e ∈ Finset.Ico 1 M,
        max (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 *
          ((Nat.totient e : ℝ) / (e : ℝ))) -
      ∑ e ∈ Finset.Ico 1 M, 3 * (e.divisors.card : ℝ) ≤ (Sset.card : ℝ) := by
    rw [hS_card, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
    have hL_ge : (e : ℝ) / ((s - h : ℕ) : ℝ) ≤ (b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hsh_pos hrw_pos]
      have : ((r + w : ℕ) : ℝ) ≤ (b : ℝ) * ((s - h : ℕ) : ℝ) := by exact_mod_cast hrw_le_sh
      nlinarith only [this, Nat.cast_nonneg (α := ℝ) e]
    have hdet := detRightSet_card_ge (n := n)
      (U := (b : ℝ) * (e : ℝ) / (r : ℝ)) hhs_lt hcop_hs he1 hL_ge
    have hscale : (b : ℝ) / (s : ℝ) *
        (max (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 *
          ((Nat.totient e : ℝ) / (e : ℝ))) =
        max (min (n : ℝ) ((b : ℝ) * (e : ℝ) / (r : ℝ)) -
          (b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 / (s : ℝ) *
          ((Nat.totient e : ℝ) / (e : ℝ)) := by
      have hmin : (b : ℝ) * min μ ((e : ℝ) / (r : ℝ)) =
          min (n : ℝ) ((b : ℝ) * (e : ℝ) / (r : ℝ)) := by
        rw [mul_min_of_nonneg _ _ hb_pos.le]
        congr 1
        · dsimp only [μ]; field_simp [hb_pos.ne']
        · ring
      have hmax : (b : ℝ) *
          max (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 =
          max (min (n : ℝ) ((b : ℝ) * (e : ℝ) / (r : ℝ)) -
            (b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 := by
        rw [mul_max_of_nonneg _ _ hb_pos.le, mul_zero, mul_sub, hmin]
        congr 1; ring
      calc _ = ((b : ℝ) * max (min μ ((e : ℝ) / (r : ℝ)) -
              (e : ℝ) / ((r + w : ℕ) : ℝ)) 0) / (s : ℝ) * ((Nat.totient e : ℝ) / (e : ℝ)) := by ring
        _ = _ := by rw [hmax]
    linarith only [hdet, hscale]
  have hmain : (n : ℝ) / 4 ≤ (b : ℝ) / (s : ℝ) *
      (∑ e ∈ Finset.Ico 1 M,
        max (min μ ((e : ℝ) / (r : ℝ)) - (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 *
          ((Nat.totient e : ℝ) / (e : ℝ))) := by
    have hB := B_sum_ge hμ1 hr1 (by omega : 1 ≤ w)
    have h1 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ (b : ℝ) / (s : ℝ))
    have h2 : (n : ℝ) / 4 ≤ (b : ℝ) / (s : ℝ) * (μ ^ 2 * (w : ℝ) / 4) := by
      have hs_le : (s : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_ge_s
      have hEq : (b : ℝ) / (s : ℝ) * (μ ^ 2 * (w : ℝ) / 4) =
          (n : ℝ) / 4 * (μ * ((w : ℝ) / (s : ℝ))) := by
        dsimp only [μ]; field_simp [hb_pos.ne', hs_pos.ne']
      rw [hEq]
      have hge1 : 1 ≤ μ * ((w : ℝ) / (s : ℝ)) := by
        have h1' : 1 ≤ (w : ℝ) / (s : ℝ) := (one_le_div hs_pos).mpr hs_le
        nlinarith only [hμ1, h1']
      nlinarith only [hge1, hn_pos]
    linarith only [h1, h2]
  have hcard_le : (Sset.card : ℝ) ≤ (elemCount n a b : ℝ) := by
    exact_mod_cast (Finset.card_le_card hS_sub)
  have herr_M : ∑ e ∈ Finset.Ico 1 M, 3 * (e.divisors.card : ℝ) ≤ (ε / 2) * (n : ℝ) :=
    herr_div_eps
  nlinarith only [hcard_le, hS_ge, hmain, herr_M, hε, hn_pos]

/-- Case 3L: Enclosing Farey gap `[h/s, h₂/s₂]` with smaller denominator on the left (`s < s₂`). -/
private lemma elemCount_case_gap_left {n a b Q h s h₂ s₂ : ℕ} {ε : ℝ}
    (hn3 : 3 ≤ n) (ha : 1 ≤ a) (hab : a + 2 ≤ b) (hb3 : 3 ≤ b) (hbn : b ≤ n)
    (hQ1 : 1 ≤ Q) (hε : 0 < ε) (hb3_le : b ^ 3 ≤ 32 * Q ^ 4)
    (hμ_lt : (n : ℝ) / (b : ℝ) < 32 * (Real.log (n : ℝ) + 1))
    (hL_small4 : (Real.log (n : ℝ) + 1) ^ 8 / (n : ℝ) ≤ ε ^ 4 / (10 : ℝ) ^ 24)
    (hs1 : 1 ≤ s) (hhs_le : h ≤ s) (hcop_hs : Nat.Coprime h s) (hs0_pos : 1 ≤ s₂)
    (hαβ : ((a : ℚ) / (b : ℚ)) < (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ)))
    (hp1_le : fareyVal (h, s) ≤ ((a : ℚ) / (b : ℚ)))
    (hp2_ge : (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ)) ≤ fareyVal (h₂, s₂))
    (hdet_gap : h₂ * s = h * s₂ + 1) (hQ_lt_sum : Q < s + s₂)
    (hs1s2_lt : s * s₂ < b) (hside : s < s₂) :
    (1 / 4 - ε) * (n : ℝ) ≤ (elemCount n a b : ℝ) := by
  set μ : ℝ := (n : ℝ) / (b : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hμ1 : 1 ≤ μ := (one_le_div hb_pos).mpr (by exact_mod_cast hbn)
  have hQ_lt_2s0 : Q < 2 * s₂ := by omega
  have hs_Q : s * Q < 2 * b := by nlinarith only [hQ_lt_2s0, hs1s2_lt, hs1]
  have hhs_lt : h < s := by
    by_contra hge
    have heq : h = s := by omega
    have hval : fareyVal (h, s) = 1 := by
      unfold fareyVal; rw [heq, div_self (by exact_mod_cast (by omega : s ≠ 0))]
    have hlt1 : ((a : ℚ) / (b : ℚ)) < 1 := by
      rw [div_lt_one (by exact_mod_cast (by omega : 0 < b))]
      exact_mod_cast (by omega : a < b)
    linarith only [hp1_le, hval, hlt1]
  have hr_nn : b * h ≤ a * s := by
    unfold fareyVal at hp1_le
    have h1 : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (by omega : 0 < s)
    have h2 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
    rw [div_le_div_iff₀ h1 h2] at hp1_le
    have : h * b ≤ a * s := by exact_mod_cast hp1_le
    linarith
  set r := a * s - b * h
  set w := s + h
  have hw_ge_s : s ≤ w := by omega
  have hrw_pos_nat : (b - 1) * h + (r + w) = (a + 1) * s := by
    have hbh : b * h = (b - 1) * h + h := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ b)
      nlinarith only [this]
    have has1 : (a + 1) * s = a * s + s := by ring
    dsimp only [r, w]
    omega
  have hr_Q : r * Q < 2 * b := by
    have hgap_r : r * s₂ ≤ b := by
      have h1 : ((a : ℚ) / (b : ℚ)) - fareyVal (h, s) ≤
          fareyVal (h₂, s₂) - fareyVal (h, s) := by linarith only [hp2_ge, hαβ]
      have hLHS : ((a : ℚ) / (b : ℚ)) - fareyVal (h, s) =
          (r : ℚ) / ((b * s : ℕ) : ℚ) := by
        unfold fareyVal
        have hsQ : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
        have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
        rw [div_sub_div _ _ hbQ hsQ]
        have hrQ : (r : ℚ) = (a : ℚ) * (s : ℚ) - (b : ℚ) * (h : ℚ) := by
          have : ((r + b * h : ℕ) : ℚ) = ((a * s : ℕ) : ℚ) := by
            exact_mod_cast (by omega : r + b * h = a * s)
          push_cast at this; linarith
        rw [hrQ]; push_cast; ring
      have hRHS : fareyVal (h₂, s₂) - fareyVal (h, s) = (1 : ℚ) / ((s₂ * s : ℕ) : ℚ) := by
        unfold fareyVal
        have hsQ : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
        have hs0Q : (s₂ : ℚ) ≠ 0 := by exact_mod_cast (by omega : s₂ ≠ 0)
        rw [div_sub_div _ _ hs0Q hsQ]
        have hdetQ : (h₂ : ℚ) * (s : ℚ) - (s₂ : ℚ) * (h : ℚ) = 1 := by
          have : ((h₂ * s : ℕ) : ℚ) = ((h * s₂ + 1 : ℕ) : ℚ) := by exact_mod_cast hdet_gap
          push_cast at this; linarith
        rw [hdetQ]; push_cast; ring
      rw [hLHS, hRHS] at h1
      have hd1 : (0 : ℚ) < ((b * s : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_pos (by omega : 0 < b) (by omega : 0 < s))
      have hd2 : (0 : ℚ) < ((s₂ * s : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_pos (by omega : 0 < s₂) (by omega : 0 < s))
      rw [div_le_div_iff₀ hd1 hd2, one_mul] at h1
      have hnat : r * (s₂ * s) ≤ b * s := by exact_mod_cast h1
      exact Nat.le_of_mul_le_mul_right (by linarith : r * s₂ * s ≤ b * s) (by omega)
    by_cases hr0' : r = 0
    · rw [hr0', zero_mul]; omega
    · have hr_pos' : 0 < r := by omega
      have hrQ_lt : r * Q < r * (2 * s₂) := Nat.mul_lt_mul_of_pos_left hQ_lt_2s0 hr_pos'
      nlinarith only [hrQ_lt, hgap_r]
  have hrw_Q : (r + w) * Q < 6 * b := by
    have hw_le : w ≤ 2 * s := by omega
    nlinarith only [hr_Q, hs_Q, hw_le]
  set M := ⌈μ * ((r + w : ℕ) : ℝ)⌉₊
  have herr_div_eps := case3_divisor_error_le hn3 hb3 hbn hQ1 hε hb3_le (by omega) hrw_Q hμ_lt hL_small4
  have hrw_le_sh : r + w ≤ b * (s - h) := by
    have h1 : (b - 1) * (s - h) + (b - 1) * h = (b - 1) * s := by
      rw [← mul_add, Nat.sub_add_cancel hhs_le]
    have h2 : (a + 1) * s ≤ (b - 1) * s := Nat.mul_le_mul_right s (by omega)
    have h3 : r + w ≤ (b - 1) * (s - h) := by omega
    have h4 : (b - 1) * (s - h) ≤ b * (s - h) := Nat.mul_le_mul_right _ (Nat.sub_le b 1)
    exact le_trans h3 h4
  have hsh_pos : (0 : ℝ) < ((s - h : ℕ) : ℝ) := by
    have : 1 ≤ s - h := by omega
    positivity
  by_cases hr0 : r = 0
  · have hh1 : 1 ≤ h := by
      by_contra h0
      have hh0 : h = 0 := by omega
      have hs_eq1 : s = 1 := by
        rw [hh0, Nat.coprime_zero_left] at hcop_hs
        exact hcop_hs
      dsimp only [r] at hr0
      rw [hh0, hs_eq1] at hr0
      omega
    have hLeq : ((a : ℚ) / (b : ℚ)) = fareyVal (h, s) := by
      unfold fareyVal
      have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      have hsQ : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
      rw [div_eq_div_iff hbQ hsQ]
      have heq_nat : a * s = h * b := by
        have : a * s = b * h := by omega
        linarith
      exact_mod_cast heq_nat
    let Sset := (Finset.Ico 1 M).biUnion
      (fun e => detRightSet h s e n ((b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ)) ((n : ℝ) + 1))
    have hS_sub : Sset ⊆ (fareyFinset n).filter (fun p =>
        ((a : ℚ) / (b : ℚ)) < fareyVal p ∧
        fareyVal p < (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ))) := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨e, he, hp'⟩
      simp only [detRightSet, Finset.mem_filter] at hp'
      have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
      have hrw_pos : (0 : ℝ) < ((r + w : ℕ) : ℝ) := by positivity
      have hbe_lt : b * e < (r + w) * p.2 := by
        have h1 : (b : ℝ) * (e : ℝ) < ((r + w : ℕ) : ℝ) * (p.2 : ℝ) := by
          have := (div_lt_iff₀ hrw_pos).mp hp'.2.2.1; linarith
        exact_mod_cast h1
      have hp2_pos : 0 < p.2 := by
        have := (mem_fareyFinset.mp hp'.1).1; omega
      have hdet : s * p.1 = h * p.2 + e := hp'.2.1
      have hcross1 : h * p.2 < p.1 * s := by nlinarith only [hdet, he1]
      have hcross2 : p.1 * (b - 1) < (a + 1) * p.2 := by
        have hbe' : (b - 1) * e < (r + w) * p.2 :=
          lt_of_le_of_lt (Nat.mul_le_mul_right e (Nat.sub_le b 1)) hbe_lt
        nlinarith only [hrw_pos_nat, hdet, hbe', hs1]
      refine Finset.mem_filter.mpr ⟨hp'.1, ?_, ?_⟩
      · rw [hLeq]; unfold fareyVal
        have h1 : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (by omega : 0 < s)
        have h2 : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hp2_pos
        rw [div_lt_div_iff₀ h1 h2]; exact_mod_cast hcross1
      · unfold fareyVal
        have h1 : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hp2_pos
        have h2 : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
        rw [div_lt_div_iff₀ h1 h2]; exact_mod_cast hcross2
    have hS_card : Sset.card = ∑ e ∈ Finset.Ico 1 M,
        (detRightSet h s e n ((b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ)) ((n : ℝ) + 1)).card := by
      apply Finset.card_biUnion
      intro e₁ _ e₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [detRightSet, Finset.mem_filter] at hp1 hp2
      omega
    have hS_ge : (b : ℝ) / (s : ℝ) * (μ * S_tot (μ * ((r + w : ℕ) : ℝ))) -
        ∑ e ∈ Finset.Ico 1 M, 3 * (e.divisors.card : ℝ) ≤ (Sset.card : ℝ) := by
      rw [hS_card, Nat.cast_sum, ← T_sum_eq (by linarith only [hμ1]) (by omega : 1 ≤ r + w),
          Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun e he => ?_
      have he1 : 1 ≤ e := (Finset.mem_Ico.mp he).1
      have hrw_pos : (0 : ℝ) < ((r + w : ℕ) : ℝ) := by positivity
      have hL_ge : (e : ℝ) / ((s - h : ℕ) : ℝ) ≤ (b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hsh_pos hrw_pos]
        have : ((r + w : ℕ) : ℝ) ≤ (b : ℝ) * ((s - h : ℕ) : ℝ) := by exact_mod_cast hrw_le_sh
        nlinarith only [this, Nat.cast_nonneg (α := ℝ) e]
      have hdet := detRightSet_card_ge (n := n) (U := (n : ℝ) + 1) hhs_lt hcop_hs he1 hL_ge
      have hmin : min (n : ℝ) ((n : ℝ) + 1) = (n : ℝ) := min_eq_left (by linarith)
      rw [hmin] at hdet
      have hscale : (b : ℝ) / (s : ℝ) *
          (max (μ - (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 * ((Nat.totient e : ℝ) / (e : ℝ))) =
          max ((n : ℝ) - (b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 / (s : ℝ) *
          ((Nat.totient e : ℝ) / (e : ℝ)) := by
        have hEq : (b : ℝ) * (μ - (e : ℝ) / ((r + w : ℕ) : ℝ)) =
            (n : ℝ) - (b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ) := by
          dsimp only [μ]; field_simp [hb_pos.ne', hrw_pos.ne']
        have hmax : (b : ℝ) * max (μ - (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 =
            max ((n : ℝ) - (b : ℝ) * (e : ℝ) / ((r + w : ℕ) : ℝ)) 0 := by
          rw [mul_max_of_nonneg _ _ hb_pos.le, mul_zero, hEq]
        calc _ = ((b : ℝ) * max (μ - (e : ℝ) / ((r + w : ℕ) : ℝ)) 0) / (s : ℝ) *
              ((Nat.totient e : ℝ) / (e : ℝ)) := by ring
          _ = _ := by rw [hmax]
      linarith only [hdet, hscale]
    have hmain : (n : ℝ) / 4 ≤ (b : ℝ) / (s : ℝ) * (μ * S_tot (μ * ((r + w : ℕ) : ℝ))) := by
      have hge2 : 2 ≤ μ * ((r + w : ℕ) : ℝ) := by
        have h2' : (2 : ℝ) ≤ ((r + w : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ r + w)
        nlinarith only [hμ1, h2']
      have hSq := S_ge_quarter hge2
      have h1 : (b : ℝ) / (s : ℝ) * (μ * (μ * ((r + w : ℕ) : ℝ) / 4)) ≤
          (b : ℝ) / (s : ℝ) * (μ * S_tot (μ * ((r + w : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSq (by positivity)) (by positivity)
      have h2 : (n : ℝ) / 4 ≤ (b : ℝ) / (s : ℝ) * (μ * (μ * ((r + w : ℕ) : ℝ) / 4)) := by
        have hs_le : (s : ℝ) ≤ ((r + w : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ r + w)
        have hEq : (b : ℝ) / (s : ℝ) * (μ * (μ * ((r + w : ℕ) : ℝ) / 4)) =
            (n : ℝ) / 4 * (μ * (((r + w : ℕ) : ℝ) / (s : ℝ))) := by
          dsimp only [μ]; field_simp [hb_pos.ne', hs_pos.ne']
        rw [hEq]
        have hge1 : 1 ≤ μ * (((r + w : ℕ) : ℝ) / (s : ℝ)) := by
          have h1' : 1 ≤ ((r + w : ℕ) : ℝ) / (s : ℝ) := (one_le_div hs_pos).mpr hs_le
          nlinarith only [hμ1, h1']
        nlinarith only [hge1, hn_pos]
      linarith only [h1, h2]
    have hcard_le : (Sset.card : ℝ) ≤ (elemCount n a b : ℝ) := by
      exact_mod_cast (Finset.card_le_card hS_sub)
    have herr_M : ∑ e ∈ Finset.Ico 1 M, 3 * (e.divisors.card : ℝ) ≤ (ε / 2) * (n : ℝ) :=
      herr_div_eps
    nlinarith only [hcard_le, hS_ge, hmain, herr_M, hε, hn_pos]
  · exact elemCount_case_gap_left_pos hb3 hbn hε hs1 hhs_lt hcop_hs (by omega) hw_ge_s
      (by omega) hrw_pos_nat hrw_le_sh herr_div_eps

/-- Uniform quantitative lower bound for every elementary interval `I_{a,b}` with `3 ≤ b ≤ n`:
for every `ε > 0`, eventually (for all sufficiently large `n` uniformly in `a, b`),
`elemCount n a b ≥ (1/4 - ε) * n`. -/
theorem elemCount_uniform_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ,
      1 ≤ a → a + 2 ≤ b → 3 ≤ b → b ≤ n → Nat.Coprime a b →
      (1 / 4 - ε) * (n : ℝ) ≤ (elemCount n a b : ℝ) := by
  let δ : ℝ := min (1 / 1024) (min (ε ^ 4 / (10 : ℝ) ^ 24) (ε ^ 2 / (10 : ℝ) ^ 20))
  have hδ : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp tendsto_log_add_one_pow8_div) δ hδ
  filter_upwards [eventually_ge_atTop (max N₀ 64)] with n hn a b ha hab hb3 hbn _hcop_ab
  have hn64 : 64 ≤ n := le_trans (le_max_right _ _) hn
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set L : ℝ := Real.log (n : ℝ) + 1
  have hL2 : 2 ≤ L := by dsimp only [L]; linarith [one_le_log_of_ge_three hn3]
  have hL_small : L ^ 8 / (n : ℝ) < δ := by
    have h := hN₀ n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hδ1 : δ ≤ 1 / 1024 := min_le_left _ _
  have hδ2 : δ ≤ ε ^ 4 / (10 : ℝ) ^ 24 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ3 : δ ≤ ε ^ 2 / (10 : ℝ) ^ 20 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  by_cases hb_small : (b : ℝ) ≤ (n : ℝ) / (32 * L)
  · exact elemCount_case_small_b hn3 hab hb3 hε hb_small
  push Not at hb_small
  have hμ_lt : (n : ℝ) / (b : ℝ) < 32 * L := by
    have h1 : (n : ℝ) < 32 * L * (b : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 32 * L)).mp hb_small
      linarith
    exact (div_lt_iff₀ hb_pos).mpr h1
  have hb16 : 16 ≤ b := by
    have hL1_div : L / (n : ℝ) < 1 / 1024 := by
      have hL_le : L ≤ L ^ 8 := by
        have h1 : (1 : ℝ) ≤ L := by linarith only [hL2]
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 8 := pow_le_pow_right₀ h1 (by norm_num)
      have := div_le_div_of_nonneg_right hL_le hn_pos.le
      linarith only [this, hL_small, hδ1]
    have hn_gt : 1024 * L < (n : ℝ) := by
      have := (div_lt_iff₀ hn_pos).mp hL1_div
      linarith
    have hb_gt : (16 : ℝ) < (b : ℝ) := by
      have : (16 : ℝ) < (n : ℝ) / (32 * L) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * L)]
        linarith only [hn_gt, hL2]
      linarith only [this, hb_small]
    have : 16 < b := by exact_mod_cast hb_gt
    omega
  set Q := Nat.sqrt (b * Nat.sqrt b)
  have hQ4_le : Q ^ 4 ≤ b ^ 3 := Q_pow4_le b
  have hb3_le : b ^ 3 ≤ 32 * Q ^ 4 := (b_pow3_le_32_Q_pow4 hb16).1
  have hQ1 : 1 ≤ Q := (b_pow3_le_32_Q_pow4 hb16).2
  have hQ_le_b : Q ≤ b := by
    by_contra hgt
    push Not at hgt
    have : b ^ 4 < Q ^ 4 := Nat.pow_lt_pow_left hgt (by decide)
    have : b ^ 3 < b ^ 4 := by nlinarith
    omega
  by_cases hsmall : 0 < fareyCountIn Q ((a : ℚ) / (b : ℚ)) (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ))
  · exact elemCount_case_small_rat hn3 ha hab hb3 hbn hε hQ4_le hQ_le_b hb_small
      (le_trans hL_small.le hδ2) hsmall
  · have hempty : fareyCountIn Q ((a : ℚ) / (b : ℚ)) (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ)) = 0 := by
      omega
    have hα0 : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) := by positivity
    have hβ1 : (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ)) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (by omega : 0 < b - 1))]
      exact_mod_cast (by omega : a + 1 ≤ b - 1)
    have hαβ : ((a : ℚ) / (b : ℚ)) < (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ)) := by
      have h1 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
      have h2 : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
      rw [div_lt_div_iff₀ h1 h2]
      have hb1 : (b - 1) + 1 = b := by omega
      have hcross : a * (b - 1) < (a + 1) * b := by nlinarith only [hb1, hb3]
      exact_mod_cast hcross
    obtain ⟨⟨h₁, s₁⟩, ⟨h₂, s₂⟩, hp1_mem, hp2_mem, hp1_le, hp2_ge, hdet_gap, hQ_lt_sum⟩ :=
      exists_enclosing_farey_gap hQ1 hα0 hαβ hβ1 hempty
    rw [mem_fareyFinset] at hp1_mem hp2_mem
    have hs1s2_lt : s₁ * s₂ < b := by
      have hgap_val : (1 : ℚ) / ((s₁ * s₂ : ℕ) : ℚ) = fareyVal (h₂, s₂) - fareyVal (h₁, s₁) := by
        unfold fareyVal
        have hs1_pos : (s₁ : ℚ) ≠ 0 := by exact_mod_cast (by omega : s₁ ≠ 0)
        have hs2_pos : (s₂ : ℚ) ≠ 0 := by exact_mod_cast (by omega : s₂ ≠ 0)
        push_cast
        rw [div_sub_div _ _ hs2_pos hs1_pos]
        have hdetQ : (h₂ : ℚ) * (s₁ : ℚ) - (h₁ : ℚ) * (s₂ : ℚ) = 1 := by
          have : ((h₂ * s₁ : ℕ) : ℚ) = ((h₁ * s₂ + 1 : ℕ) : ℚ) := by exact_mod_cast hdet_gap
          push_cast at this; linarith
        rw [show (h₂ : ℚ) * (s₁ : ℚ) - (s₂ : ℚ) * (h₁ : ℚ) = 1 by linarith only [hdetQ]]
        ring
      have hlen_gt : (1 : ℚ) / (b : ℚ) < (((a + 1 : ℕ) : ℚ) / ((b - 1 : ℕ) : ℚ)) - ((a : ℚ) / (b : ℚ)) := by
        have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
        have hb1Q : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
        have hcast : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by simpa using Nat.cast_sub (by omega : 1 ≤ b)
        rw [hcast]
        have hne : (b : ℚ) - 1 ≠ 0 := by linarith [hcast, hb1Q]
        have hdiff : (((a + 1 : ℕ) : ℚ) / ((b : ℚ) - 1) - (a : ℚ) / (b : ℚ)) - 1 / (b : ℚ) =
            ((a : ℚ) + 1) / ((b : ℚ) * ((b : ℚ) - 1)) := by
          push_cast; field_simp [hbQ.ne', hne]; ring
        have hpos : (0 : ℚ) < ((a : ℚ) + 1) / ((b : ℚ) * ((b : ℚ) - 1)) := by
          have : (0 : ℚ) < (b : ℚ) - 1 := by linarith [hcast, hb1Q]
          positivity
        linarith only [hdiff, hpos]
      have h1 : (1 : ℚ) / (b : ℚ) < (1 : ℚ) / ((s₁ * s₂ : ℕ) : ℚ) := by
        linarith only [hgap_val, hlen_gt, hp1_le, hp2_ge]
      have h2 : ((s₁ * s₂ : ℕ) : ℚ) < (b : ℚ) := by
        have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
        have hsQ : (0 : ℚ) < ((s₁ * s₂ : ℕ) : ℚ) := by
          exact_mod_cast (Nat.mul_pos (by omega : 0 < s₁) (by omega : 0 < s₂))
        rwa [div_lt_div_iff₀ hbQ hsQ, one_mul, one_mul] at h1
      exact_mod_cast h2
    by_cases hside : s₂ ≤ s₁
    · exact elemCount_case_gap_right hn3 hb3 hbn hQ1 hε hb3_le hμ_lt
        (le_trans hL_small.le hδ2) (le_trans hL_small.le hδ3)
        hp2_mem.1 hp2_mem.2.2.1 hp2_mem.2.2.2 hp1_mem.1
        hαβ hp1_le hp2_ge hdet_gap hQ_lt_sum hs1s2_lt hside
    · push Not at hside
      exact elemCount_case_gap_left hn3 ha hab hb3 hbn hQ1 hε hb3_le hμ_lt
        (le_trans hL_small.le hδ2)
        hp1_mem.1 hp1_mem.2.2.1 hp1_mem.2.2.2 hp2_mem.1
        hαβ hp1_le hp2_ge hdet_gap hQ_lt_sum hs1s2_lt hside

/-! ### Section 6: Explicit Upper Bound (van Doorn) & Existence of Badly Ordered Pairs -/

private lemma coprime_vanDoorn_left {m : ℕ} (hm : 1 ≤ m) : Nat.Coprime (2 * m - 1) (4 * m) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd (2 * m - 1) (4 * m) ∣ 2 * m - 1 := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (2 * m - 1) (4 * m) ∣ 4 * m := Nat.gcd_dvd_right _ _
  have hd_two : Nat.gcd (2 * m - 1) (4 * m) ∣ 2 := by
    have h1 : Nat.gcd (2 * m - 1) (4 * m) ∣ 2 * (2 * m - 1) := dvd_mul_of_dvd_right hd1 2
    have h2 : 2 * (2 * m - 1) + 2 = 4 * m := by omega
    exact (Nat.dvd_add_right h1).mp (h2.symm ▸ hd2)
  rcases (Nat.dvd_prime Nat.prime_two).mp hd_two with h | h
  · exact h
  · exfalso
    have h2dvd : 2 ∣ 2 * m - 1 := dvd_trans (dvd_of_eq h.symm) hd1
    omega

private lemma coprime_vanDoorn_right {m : ℕ} (hm : 1 ≤ m) : Nat.Coprime (2 * m) (4 * m - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd (2 * m) (4 * m - 1) ∣ 2 * m := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (2 * m) (4 * m - 1) ∣ 4 * m - 1 := Nat.gcd_dvd_right _ _
  have hd_one : Nat.gcd (2 * m) (4 * m - 1) ∣ 1 := by
    have h1 : Nat.gcd (2 * m) (4 * m - 1) ∣ 2 * (2 * m) := dvd_mul_of_dvd_right hd1 2
    have h2 : (4 * m - 1) + 1 = 2 * (2 * m) := by omega
    exact (Nat.dvd_add_right hd2).mp (h2.symm ▸ h1)
  exact Nat.eq_one_of_dvd_one hd_one

/-- For every `n ≥ 4`, the pair `((2m-1)/(4m), (2m)/(4m-1))` with `m = n / 4` is a badly
ordered pair in `F_n`. -/
lemma exists_badlyOrdered {n : ℕ} (hn : 4 ≤ n) :
    ∃ p ∈ fareyFinset n, ∃ q ∈ fareyFinset n, BadlyOrdered p q := by
  set m := n / 4
  have hm : 1 ≤ m := by omega
  have h4m : 4 * m ≤ n := Nat.mul_div_le n 4
  refine ⟨(2 * m - 1, 4 * m), ?_, (2 * m, 4 * m - 1), ?_, ?_, by omega, by omega⟩
  · rw [mem_fareyFinset]; exact ⟨by omega, h4m, by omega, coprime_vanDoorn_left hm⟩
  · rw [mem_fareyFinset]; exact ⟨by omega, by omega, by omega, coprime_vanDoorn_right hm⟩
  · unfold fareyVal
    have h1 : (0 : ℚ) < ((4 * m : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 4 * m)
    have h2 : (0 : ℚ) < ((4 * m - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 4 * m - 1)
    rw [div_lt_div_iff₀ h1 h2]
    have hcross : (2 * m - 1) * (4 * m - 1) < (2 * m) * (4 * m) := by
      have hsub1 : (2 * m - 1) + 1 = 2 * m := by omega
      have hsub2 : (4 * m - 1) + 1 = 4 * m := by omega
      nlinarith
    exact_mod_cast hcross

/-- van Doorn's explicit upper bound: for all `n ≥ 8`, `minBadlyOrderedGap n ≤ n / 4 + 6`. -/
theorem minBadlyOrderedGap_le {n : ℕ} (hn : 8 ≤ n) :
    minBadlyOrderedGap n ≤ n / 4 + 6 := by
  set m := n / 4
  have hm : 2 ≤ m := by omega
  have h4m : 4 * m ≤ n := Nat.mul_div_le n 4
  have hn_le : n ≤ 4 * m + 3 := by omega
  let pL : ℕ × ℕ := (2 * m - 1, 4 * m)
  let pR : ℕ × ℕ := (2 * m, 4 * m - 1)
  have hpL_mem : pL ∈ fareyFinset n := by
    rw [mem_fareyFinset]; dsimp only [pL]
    exact ⟨by omega, h4m, by omega, coprime_vanDoorn_left (by omega)⟩
  have hpR_mem : pR ∈ fareyFinset n := by
    rw [mem_fareyFinset]; dsimp only [pR]
    exact ⟨by omega, by omega, by omega, coprime_vanDoorn_right (by omega)⟩
  have hbad : BadlyOrdered pL pR := by
    dsimp only [BadlyOrdered, pL, pR]
    refine ⟨?_, by omega, by omega⟩
    unfold fareyVal
    have h1 : (0 : ℚ) < ((4 * m : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 4 * m)
    have h2 : (0 : ℚ) < ((4 * m - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 4 * m - 1)
    rw [div_lt_div_iff₀ h1 h2]
    have hcross : (2 * m - 1) * (4 * m - 1) < (2 * m) * (4 * m) := by
      have hsub1 : (2 * m - 1) + 1 = 2 * m := by omega
      have hsub2 : (4 * m - 1) + 1 = 4 * m := by omega
      nlinarith
    exact_mod_cast hcross
  have hle_count : minBadlyOrderedGap n ≤ fareyCountIn n (fareyVal pL) (fareyVal pR) :=
    Nat.sInf_le ⟨pL, hpL_mem, pR, hpR_mem, hbad, rfl⟩
  suffices hcnt : fareyCountIn n (fareyVal pL) (fareyVal pR) ≤ m + 6 by omega
  unfold fareyCountIn
  let S0 : Finset (ℕ × ℕ) := {(1, 2)}
  let S1 : Finset (ℕ × ℕ) := (Finset.Icc m (2 * m + 1)).image (fun p => (p, 2 * p + 1))
  let S2 : Finset (ℕ × ℕ) := {(2 * m, 4 * m + 2)}
  let S3 : Finset (ℕ × ℕ) := (Finset.Icc (2 * m + 1) (2 * m + 2)).image (fun p => (p, 2 * p - 1))
  have hsub : (fareyFinset n).filter (fun x => fareyVal pL < fareyVal x ∧ fareyVal x < fareyVal pR) ⊆
      S0 ∪ S1 ∪ S2 ∪ S3 := by
    intro ⟨p, q⟩ hx
    simp only [Finset.mem_filter, mem_fareyFinset] at hx
    rcases hx with ⟨⟨hq1, hqn, hpq, hcop⟩, hlo, hhi⟩
    have hcrossL : (2 * m - 1) * q < 4 * m * p := by
      unfold fareyVal at hlo
      have h1 : (0 : ℚ) < ((4 * m : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 4 * m)
      have h2 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
      rw [div_lt_div_iff₀ h1 h2] at hlo
      have : (2 * m - 1) * q < p * (4 * m) := by exact_mod_cast hlo
      linarith
    have hcrossR : (4 * m - 1) * p < 2 * m * q := by
      unfold fareyVal at hhi
      have h1 : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
      have h2 : (0 : ℚ) < ((4 * m - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 4 * m - 1)
      rw [div_lt_div_iff₀ h1 h2] at hhi
      have : p * (4 * m - 1) < (2 * m) * q := by exact_mod_cast hhi
      linarith
    rcases lt_trichotomy (2 * p) q with hlt | heq | hgt
    · set e := q - 2 * p
      have he1 : 1 ≤ e := by omega
      have hqeq : q = 2 * p + e := by omega
      have h2p_gt : (2 * m - 1) * e < 2 * p := by
        have hsub1 : (2 * m - 1) + 1 = 2 * m := by omega
        nlinarith
      have h2me : 2 * m * e < 4 * m + 3 := by
        have hsub1 : (2 * m - 1) + 1 = 2 * m := by omega
        nlinarith
      have he_le2 : e ≤ 2 := by nlinarith
      rcases (by omega : e = 1 ∨ e = 2) with he_1 | he_2
      · rw [he_1, mul_one] at h2p_gt
        have hp_lo : m ≤ p := by omega
        have hp_hi : p ≤ 2 * m + 1 := by omega
        apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp_lo, hp_hi⟩,
          Prod.ext rfl (by omega)⟩
      · rw [he_2] at h2p_gt
        have hp_eq : p = 2 * m := by omega
        apply Finset.mem_union_left; apply Finset.mem_union_right
        simp only [S2, Finset.mem_singleton]
        exact Prod.ext (by omega) (by omega)
    · have hp1 : p = 1 := by
        have : p ∣ q := ⟨2, by omega⟩
        have : p ∣ Nat.gcd p q := Nat.dvd_gcd dvd_rfl this
        rw [hcop.gcd_eq_one] at this
        exact Nat.eq_one_of_dvd_one this
      apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
      simp only [S0, Finset.mem_singleton]
      exact Prod.ext (by omega) (by omega)
    · set t := 2 * p - q
      have ht1 : 1 ≤ t := by omega
      have hqeq : q + t = 2 * p := by omega
      have hp_gt : 2 * m * t < p := by
        have hsub2 : (4 * m - 1) + 1 = 4 * m := by omega
        nlinarith
      have ht_eq1 : t = 1 := by nlinarith
      have hp_lo : 2 * m + 1 ≤ p := by nlinarith
      have hp_hi : p ≤ 2 * m + 2 := by omega
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp_lo, hp_hi⟩,
        Prod.ext rfl (by omega)⟩
  have hS0 : S0.card = 1 := by simp [S0]
  have hS1 : S1.card ≤ m + 2 := by
    calc S1.card ≤ (Finset.Icc m (2 * m + 1)).card := Finset.card_image_le
      _ = m + 2 := by rw [Nat.card_Icc]; omega
  have hS2 : S2.card = 1 := by simp [S2]
  have hS3 : S3.card ≤ 2 := by
    calc S3.card ≤ (Finset.Icc (2 * m + 1) (2 * m + 2)).card := Finset.card_image_le
      _ = 2 := by rw [Nat.card_Icc]; omega
  calc ((fareyFinset n).filter _).card
      ≤ (S0 ∪ S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub
    _ ≤ (S0 ∪ S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
    _ ≤ (S0 ∪ S1).card + S2.card + S3.card := by linarith [Finset.card_union_le (S0 ∪ S1) S2]
    _ ≤ S0.card + S1.card + S2.card + S3.card := by linarith [Finset.card_union_le S0 S1]
    _ ≤ m + 6 := by omega

/-! ### Section 7: Equivalence with Mayer–Erdős Index-Gap Function & Main Asymptotics -/

/-- For all `n ≥ 4`, the Mayer–Erdős index-gap function equals the minimum intervening count. -/
theorem maxSimilarlyOrderedGap_eq_minBadlyOrderedGap {n : ℕ} (hn : 4 ≤ n) :
    maxSimilarlyOrderedGap n = minBadlyOrderedGap n := by
  let Sbad : Set ℕ := { k : ℕ | ∃ p ∈ fareyFinset n, ∃ q ∈ fareyFinset n,
    BadlyOrdered p q ∧ fareyCountIn n (fareyVal p) (fareyVal q) = k }
  let Ssim : Set ℕ := { L : ℕ | ∀ (i j : Fin (fareySorted n).length),
    Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ L →
    SimilarlyOrdered ((fareySorted n)[i]) ((fareySorted n)[j]) }
  have hbad_ne : Sbad.Nonempty := by
    obtain ⟨p, hp, q, hq, hbad⟩ := exists_badlyOrdered hn
    exact ⟨fareyCountIn n (fareyVal p) (fareyVal q), p, hp, q, hq, hbad, rfl⟩
  have hmin_mem : minBadlyOrderedGap n ∈ Sbad := Nat.sInf_mem hbad_ne
  have hSsim_iff : ∀ L : ℕ, L ∈ Ssim ↔ L ≤ minBadlyOrderedGap n := by
    intro L
    constructor
    · intro hL
      obtain ⟨p, hp, q, hq, hbad, hcnt⟩ := hmin_mem
      obtain ⟨i, hi, hp_eq⟩ := List.mem_iff_getElem.mp (fareySorted_mem_iff.mpr hp)
      obtain ⟨j, hj, hq_eq⟩ := List.mem_iff_getElem.mp (fareySorted_mem_iff.mpr hq)
      let fi : Fin (fareySorted n).length := ⟨i, hi⟩
      let fj : Fin (fareySorted n).length := ⟨j, hj⟩
      have hij : fi < fj := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · have hij_eq : i = j := (Fin.mk.inj heq).symm
          have hpq : p = q := by
            subst hij_eq
            exact hp_eq.symm.trans hq_eq
          rw [hpq] at hbad; exact lt_irrefl _ hbad.1
        · have h1 := fareySorted_strictMono hlt
          rw [show (fareySorted n)[fj] = q from hq_eq,
              show (fareySorted n)[fi] = p from hp_eq] at h1
          exact lt_asymm hbad.1 h1
      have hgap := fareySorted_intervening_eq hij
      rw [show (fareySorted n)[fi] = p from hp_eq,
          show (fareySorted n)[fj] = q from hq_eq, hcnt] at hgap
      dsimp only [fi, fj] at hgap
      have hnot : ¬ SimilarlyOrdered ((fareySorted n)[fi]) ((fareySorted n)[fj]) := by
        rw [show (fareySorted n)[fi] = p from hp_eq,
            show (fareySorted n)[fj] = q from hq_eq]
        exact (not_similarlyOrdered_iff_badlyOrdered hp hq hbad.1).mpr hbad
      by_contra hgt
      push Not at hgt
      have hdist : Int.natAbs ((fi : ℤ) - (fj : ℤ)) ≤ L := by
        have hij' : i < j := hij
        have : Int.natAbs ((i : ℤ) - (j : ℤ)) = j - i := by omega
        rw [show (fi : ℤ) = (i : ℤ) from rfl, show (fj : ℤ) = (j : ℤ) from rfl, this]
        omega
      exact hnot (hL fi fj hdist)
    · intro hL i j hdist
      rcases lt_trichotomy i j with hij | rfl | hji
      · by_contra hnot
        have hi := fareySorted_mem_iff.mp (List.getElem_mem i.2)
        have hj := fareySorted_mem_iff.mp (List.getElem_mem j.2)
        have hlt := fareySorted_strictMono hij
        have hbad := (not_similarlyOrdered_iff_badlyOrdered hi hj hlt).mp hnot
        have hle : minBadlyOrderedGap n ≤
            fareyCountIn n (fareyVal ((fareySorted n)[i])) (fareyVal ((fareySorted n)[j])) :=
          Nat.sInf_le ⟨(fareySorted n)[i], hi, (fareySorted n)[j], hj, hbad, rfl⟩
        rw [fareySorted_intervening_eq hij] at hle
        have hij' : i.1 < j.1 := hij
        have hnat : Int.natAbs ((i : ℤ) - (j : ℤ)) = j.1 - i.1 := by omega
        omega
      · unfold SimilarlyOrdered; simp
      · by_contra hnot
        have hi := fareySorted_mem_iff.mp (List.getElem_mem i.2)
        have hj := fareySorted_mem_iff.mp (List.getElem_mem j.2)
        have hlt := fareySorted_strictMono hji
        have hnot' : ¬ SimilarlyOrdered ((fareySorted n)[j]) ((fareySorted n)[i]) := by
          intro hsim; apply hnot
          unfold SimilarlyOrdered at hsim ⊢; linarith
        have hbad := (not_similarlyOrdered_iff_badlyOrdered hj hi hlt).mp hnot'
        have hle : minBadlyOrderedGap n ≤
            fareyCountIn n (fareyVal ((fareySorted n)[j])) (fareyVal ((fareySorted n)[i])) :=
          Nat.sInf_le ⟨(fareySorted n)[j], hj, (fareySorted n)[i], hi, hbad, rfl⟩
        rw [fareySorted_intervening_eq hji] at hle
        have hji' : j.1 < i.1 := hji
        have hnat : Int.natAbs ((i : ℤ) - (j : ℤ)) = i.1 - j.1 := by omega
        omega
  have hSsim_bdd : BddAbove Ssim := ⟨minBadlyOrderedGap n, fun L hL => (hSsim_iff L).mp hL⟩
  unfold maxSimilarlyOrderedGap
  exact le_antisymm
    (csSup_le ⟨0, (hSsim_iff 0).mpr (Nat.zero_le _)⟩ (fun L hL => (hSsim_iff L).mp hL))
    (le_csSup hSsim_bdd ((hSsim_iff _).mpr le_rfl))

/-- **JSP-000837 / Erdős Problem #1005 (Intervening-Count Form)**:
The minimum number `minBadlyOrderedGap n` of Farey fractions of order `n` strictly between
any badly ordered pair satisfies `minBadlyOrderedGap n / n → 1 / 4` as `n → ∞`. -/
theorem erdos_1005 :
    Tendsto (fun n : ℕ => (minBadlyOrderedGap n : ℝ) / (n : ℝ)) atTop (nhds (1 / 4)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (elemCount_uniform_lower (ε := ε / 2) (by linarith))
  refine ⟨max N₁ (max 8 (⌈14 / ε⌉₊ + 1)), fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn8 : 8 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnε : ⌈14 / ε⌉₊ + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlo : 1 / 4 - ε / 2 ≤ (minBadlyOrderedGap n : ℝ) / (n : ℝ) := by
    have hbad_ne : { k : ℕ | ∃ p ∈ fareyFinset n, ∃ q ∈ fareyFinset n,
        BadlyOrdered p q ∧ fareyCountIn n (fareyVal p) (fareyVal q) = k }.Nonempty := by
      obtain ⟨p, hp, q, hq, hbad⟩ := exists_badlyOrdered (by omega : 4 ≤ n)
      exact ⟨fareyCountIn n (fareyVal p) (fareyVal q), p, hp, q, hq, hbad, rfl⟩
    obtain ⟨p, hp, q, hq, hbad, hcnt⟩ := Nat.sInf_mem hbad_ne
    obtain ⟨ha1, hab, hb3, hbn, hcop, hred⟩ := badlyOrdered_reduces_to_elem hp hq hbad
    have helem := hN₁ n hn1 p.1 p.2 ha1 hab hb3 hbn hcop
    have hmin_ge : (1 / 4 - ε / 2) * (n : ℝ) ≤ (minBadlyOrderedGap n : ℝ) := by
      have hleR : (elemCount n p.1 p.2 : ℝ) ≤ (minBadlyOrderedGap n : ℝ) := by
        exact_mod_cast (hcnt ▸ hred)
      linarith only [helem, hleR]
    exact (le_div_iff₀ hn_pos).mpr hmin_ge
  have hhi : (minBadlyOrderedGap n : ℝ) / (n : ℝ) ≤ 1 / 4 + ε / 2 := by
    have hup := minBadlyOrderedGap_le hn8
    have hdiv4 : ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      exact_mod_cast Nat.div_mul_le_self n 4
    have hupR : (minBadlyOrderedGap n : ℝ) ≤ (n : ℝ) / 4 + 6 := by
      have : (minBadlyOrderedGap n : ℝ) ≤ ((n / 4 : ℕ) : ℝ) + 6 := by exact_mod_cast hup
      linarith only [this, hdiv4]
    have h6 : 6 / (n : ℝ) ≤ ε / 2 := by
      have h1 : 14 / ε < (n : ℝ) := by
        have hcl : 14 / ε ≤ (⌈14 / ε⌉₊ : ℝ) := Nat.le_ceil _
        have hlt : (⌈14 / ε⌉₊ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : ⌈14 / ε⌉₊ < n)
        linarith only [hcl, hlt]
      have h2 : 14 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      rw [div_le_iff₀ hn_pos]
      linarith only [h2]
    have hdiv_up : (minBadlyOrderedGap n : ℝ) / (n : ℝ) ≤ 1 / 4 + 6 / (n : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      have hrhs : (1 / 4 + 6 / (n : ℝ)) * (n : ℝ) = (n : ℝ) / 4 + 6 := by
        field_simp [hn_pos.ne']
      linarith only [hupR, hrhs]
    linarith only [hdiv_up, h6]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hlo, hhi, hε]

/-- **JSP-000837 / Erdős Problem #1005 (Original Mayer–Erdős Index-Gap Form)**:
The largest `L = maxSimilarlyOrderedGap n` such that any two fractions in the sorted
Farey sequence `F_n` within index distance `L` are similarly ordered satisfies
`maxSimilarlyOrderedGap n / n → 1 / 4` as `n → ∞`. -/
theorem erdos_1005_index_gap :
    Tendsto (fun n : ℕ => (maxSimilarlyOrderedGap n : ℝ) / (n : ℝ)) atTop (nhds (1 / 4)) := by
  refine erdos_1005.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  rw [maxSimilarlyOrderedGap_eq_minBadlyOrderedGap hn]

end JSP000837
