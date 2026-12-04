import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# JSP-000377 / Erdős Problem #466

Can the size of a planar point set whose distances all stay away from integers
be bounded in terms of the specified parameters?

Let `maxPoints X δ` denote the maximum number of points in the closed Euclidean
disk of radius `X` in `ℝ²` such that every pairwise Euclidean distance stays at
least `δ` away from every integer.

Erdős asked whether there exists `δ > 0` such that `maxPoints X δ → ∞` as
`X → ∞`. This was answered affirmatively by R. Graham (showing
`maxPoints X (1/10) ≫ log X`), and subsequently improved by Sárközy (1976) and
Konyagin (2001).

We give a self-contained elementary proof with `δ = 1/4` via the explicit
parabolic configuration `P_k = (100^k, 10^k)` (`1 ≤ k ≤ m`), showing:
1. `validConfig_card_le`: for `X ≥ 0` and `δ > 0`, any valid configuration in
   the disk of radius `X` has bounded cardinality (establishing that `sSup` in
   `maxPoints X δ` is attained and non-vacuous);
2. `erdos_466_quantitative`: for `X ≥ 1` and `(100 : ℝ)^m + 1 ≤ X`,
   `m ≤ maxPoints X (1 / 4)`;
3. `erdos_466` & `erdos_466_real`: `∃ δ > 0`, `maxPoints X δ → ∞` as `X → ∞`.
-/

namespace JSP000377

open Filter

/-- A real number `x` stays at least `δ` away from every integer. -/
def AwayFromInt (δ x : ℝ) : Prop :=
  ∀ k : ℤ, δ ≤ |x - (k : ℝ)|

/-- A finite planar configuration in the closed disk of radius `X` whose pairwise
Euclidean distances all stay at least `δ` away from every integer. -/
def IsValidConfig (X δ : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ p ∈ S, ‖p‖ ≤ X) ∧
  (∀ p ∈ S, ∀ q ∈ S, p ≠ q → AwayFromInt δ (dist p q))

/-- `maxPoints X δ` is the maximum cardinality of a valid configuration of points
in the closed disk of radius `X` in `ℝ²` with all pairwise distances at least `δ`
away from every integer. -/
noncomputable def maxPoints (X δ : ℝ) : ℕ :=
  sSup { n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n ∧ IsValidConfig X δ S }

/-- Every point `p` in a valid configuration has coordinates bounded by `X`. -/
private lemma coord_abs_le_of_norm_le {X : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖p‖ ≤ X) (i : Fin 2) : |p i| ≤ X := by
  calc |p i| = ‖p i‖ := (Real.norm_eq_abs (p i)).symm
    _ ≤ ‖p‖ := PiLp.norm_apply_le p i
    _ ≤ X := hp

/-- Distance squared in `EuclideanSpace ℝ (Fin 2)` equals the sum of squared
coordinate differences. -/
private lemma dist_sq_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

/-- Norm squared in `EuclideanSpace ℝ (Fin 2)` equals the sum of squared coordinates. -/
private lemma norm_sq_eq (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Grid pigeonhole upper bound: any valid configuration in the closed disk of
radius `X` with separation parameter `δ > 0` has cardinality at most
`(⌊4 * X / δ⌋₊ + 1) ^ 2`. -/
theorem validConfig_card_le {X δ : ℝ} (hδ : 0 < δ)
    {S : Finset (EuclideanSpace ℝ (Fin 2))} (hS : IsValidConfig X δ S) :
    S.card ≤ (⌊4 * X / δ⌋₊ + 1) ^ 2 := by
  let M : ℕ := ⌊4 * X / δ⌋₊ + 1
  let box : EuclideanSpace ℝ (Fin 2) → ℕ × ℕ :=
    fun p => (⌊2 * (p 0 + X) / δ⌋₊, ⌊2 * (p 1 + X) / δ⌋₊)
  have hmaps : ∀ p ∈ S, box p ∈ Finset.range M ×ˢ Finset.range M := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have h0 := abs_le.mp (coord_abs_le_of_norm_le (hS.1 p hp) 0)
    have h1 := abs_le.mp (coord_abs_le_of_norm_le (hS.1 p hp) 1)
    constructor
    · have hle : 2 * (p 0 + X) / δ ≤ 4 * X / δ := by
        apply div_le_div_of_nonneg_right _ hδ.le
        linarith only [h0.2]
      exact Nat.lt_succ_of_le (Nat.floor_mono hle)
    · have hle : 2 * (p 1 + X) / δ ≤ 4 * X / δ := by
        apply div_le_div_of_nonneg_right _ hδ.le
        linarith only [h1.2]
      exact Nat.lt_succ_of_le (Nat.floor_mono hle)
  have hinj : Set.InjOn box (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro p hp q hq hbox
    by_contra hpq
    have haway := hS.2 p hp q hq hpq 0
    simp only [Int.cast_zero, sub_zero, abs_of_nonneg dist_nonneg] at haway
    have h0_eq : ⌊2 * (p 0 + X) / δ⌋₊ = ⌊2 * (q 0 + X) / δ⌋₊ := congrArg Prod.fst hbox
    have h1_eq : ⌊2 * (p 1 + X) / δ⌋₊ = ⌊2 * (q 1 + X) / δ⌋₊ := congrArg Prod.snd hbox
    have hdiff : ∀ i : Fin 2, ⌊2 * (p i + X) / δ⌋₊ = ⌊2 * (q i + X) / δ⌋₊ →
        (p i - q i) ^ 2 < (δ / 2) ^ 2 := by
      intro i hi
      have hpi := abs_le.mp (coord_abs_le_of_norm_le (hS.1 p hp) i)
      have hqi := abs_le.mp (coord_abs_le_of_norm_le (hS.1 q hq) i)
      have hnn_p : 0 ≤ 2 * (p i + X) / δ := div_nonneg (by linarith only [hpi.1]) hδ.le
      have hnn_q : 0 ≤ 2 * (q i + X) / δ := div_nonneg (by linarith only [hqi.1]) hδ.le
      have hp_lo : (⌊2 * (p i + X) / δ⌋₊ : ℝ) ≤ 2 * (p i + X) / δ := Nat.floor_le hnn_p
      have hp_hi : 2 * (p i + X) / δ < (⌊2 * (p i + X) / δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hq_lo : (⌊2 * (q i + X) / δ⌋₊ : ℝ) ≤ 2 * (q i + X) / δ := Nat.floor_le hnn_q
      have hq_hi : 2 * (q i + X) / δ < (⌊2 * (q i + X) / δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [hi] at hp_lo hp_hi
      have h1 : 2 * (p i - q i) / δ < 1 := by
        have : 2 * (p i + X) / δ - 2 * (q i + X) / δ = 2 * (p i - q i) / δ := by ring
        linarith only [hp_hi, hq_lo, this]
      have h2 : -1 < 2 * (p i - q i) / δ := by
        have : 2 * (p i + X) / δ - 2 * (q i + X) / δ = 2 * (p i - q i) / δ := by ring
        linarith only [hp_lo, hq_hi, this]
      have h3 : 2 * (p i - q i) < δ := (div_lt_one hδ).mp h1
      have h4 : -δ < 2 * (p i - q i) := by
        have := (lt_div_iff₀ hδ).mp h2
        linarith only [this]
      nlinarith only [h3, h4]
    have hd0 := hdiff 0 h0_eq
    have hd1 := hdiff 1 h1_eq
    have hdsq : dist p q ^ 2 < δ ^ 2 := by
      rw [dist_sq_eq]
      nlinarith only [hd0, hd1, hδ]
    nlinarith only [haway, hdsq, hδ]
  calc S.card ≤ (Finset.range M ×ˢ Finset.range M).card :=
        Finset.card_le_card_of_injOn box hmaps hinj
    _ = M ^ 2 := by simp [sq]

/-- The set of achievable cardinalities for `maxPoints X δ` is bounded above. -/
lemma bddAbove_validConfig_cards {X δ : ℝ} (hδ : 0 < δ) :
    BddAbove { n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n ∧ IsValidConfig X δ S } := by
  refine ⟨(⌊4 * X / δ⌋₊ + 1) ^ 2, ?_⟩
  rintro n ⟨S, rfl, hS⟩
  exact validConfig_card_le hδ hS

/-- Explicit parabolic point `P k = (100^k, 10^k)` in `ℝ²`. -/
noncomputable def parabolaPoint (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(100 : ℝ) ^ k, (10 : ℝ) ^ k]

private lemma parabolaPoint_apply_zero (k : ℕ) : parabolaPoint k 0 = (100 : ℝ) ^ k := rfl

private lemma parabolaPoint_apply_one (k : ℕ) : parabolaPoint k 1 = (10 : ℝ) ^ k := rfl

private lemma parabolaPoint_injective : Function.Injective parabolaPoint := by
  intro i j h
  have h1 : parabolaPoint i 1 = parabolaPoint j 1 := congrArg (fun p => p 1) h
  simp only [parabolaPoint_apply_one] at h1
  have hstrict : StrictMono (fun k : ℕ => (10 : ℝ) ^ k) :=
    pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 10)
  exact hstrict.injective h1

private lemma parabolaPoint_norm_le (k : ℕ) : ‖parabolaPoint k‖ ≤ (100 : ℝ) ^ k + 1 := by
  have hnn : 0 ≤ (100 : ℝ) ^ k + 1 := by positivity
  have hsq : ‖parabolaPoint k‖ ^ 2 ≤ ((100 : ℝ) ^ k + 1) ^ 2 := by
    rw [norm_sq_eq, parabolaPoint_apply_zero, parabolaPoint_apply_one]
    have hpow : ((10 : ℝ) ^ k) ^ 2 = (100 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hpow]
    have h100 : (0 : ℝ) ≤ (100 : ℝ) ^ k := by positivity
    nlinarith only [h100]
  nlinarith only [hsq, hnn, norm_nonneg (parabolaPoint k)]

private lemma parabolaPoint_dist_bounds {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    ((100 ^ j - 100 ^ i : ℕ) : ℝ) + 1 / 4 < dist (parabolaPoint i) (parabolaPoint j) ∧
    dist (parabolaPoint i) (parabolaPoint j) < ((100 ^ j - 100 ^ i : ℕ) : ℝ) + 3 / 4 := by
  have hle_100 : 100 ^ i ≤ 100 ^ j := Nat.pow_le_pow_right (by norm_num) hij.le
  have hcast_d : ((100 ^ j - 100 ^ i : ℕ) : ℝ) = (100 : ℝ) ^ j - (100 : ℝ) ^ i := by
    rw [Nat.cast_sub hle_100, Nat.cast_pow, Nat.cast_pow]
    norm_num
  set D : ℝ := (100 : ℝ) ^ j - (100 : ℝ) ^ i
  set Y : ℝ := (10 : ℝ) ^ j - (10 : ℝ) ^ i
  have h10i_pos : (0 : ℝ) < (10 : ℝ) ^ i := by positivity
  have h10i_ge : (10 : ℝ) ≤ (10 : ℝ) ^ i := by
    calc (10 : ℝ) = (10 : ℝ) ^ 1 := by norm_num
      _ ≤ (10 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hi
  have h10j_ge : 10 * (10 : ℝ) ^ i ≤ (10 : ℝ) ^ j := by
    have hsucc : i + 1 ≤ j := hij
    calc 10 * (10 : ℝ) ^ i = (10 : ℝ) ^ (i + 1) := by rw [pow_succ]; ring
      _ ≤ (10 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hsucc
  have h100_eq_i : (100 : ℝ) ^ i = ((10 : ℝ) ^ i) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h100_eq_j : (100 : ℝ) ^ j = ((10 : ℝ) ^ j) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h100j_ge : 100 * (100 : ℝ) ^ i ≤ (100 : ℝ) ^ j := by
    rw [h100_eq_i, h100_eq_j]
    nlinarith only [h10j_ge, h10i_pos]
  have h100i_ge : (100 : ℝ) ≤ (100 : ℝ) ^ i := by
    rw [h100_eq_i]; nlinarith only [h10i_ge]
  have hD_ge : 99 * (100 : ℝ) ^ i ≤ D := by
    change 99 * (100 : ℝ) ^ i ≤ (100 : ℝ) ^ j - (100 : ℝ) ^ i
    linarith only [h100j_ge]
  have hD_pos : (1 : ℝ) ≤ D := by nlinarith only [hD_ge, h100i_ge]
  have hD_upper : D ≤ (100 : ℝ) ^ j := by
    change (100 : ℝ) ^ j - (100 : ℝ) ^ i ≤ (100 : ℝ) ^ j
    linarith only [h100i_ge]
  have hD_lower_frac : 99 / 100 * (100 : ℝ) ^ j ≤ D := by
    change 99 / 100 * (100 : ℝ) ^ j ≤ (100 : ℝ) ^ j - (100 : ℝ) ^ i
    linarith only [h100j_ge]
  have hY_lower : 9 / 10 * (10 : ℝ) ^ j ≤ Y := by
    change 9 / 10 * (10 : ℝ) ^ j ≤ (10 : ℝ) ^ j - (10 : ℝ) ^ i
    linarith only [h10j_ge]
  have hY_upper : Y ≤ (10 : ℝ) ^ j := by
    change (10 : ℝ) ^ j - (10 : ℝ) ^ i ≤ (10 : ℝ) ^ j
    linarith only [h10i_pos]
  have h10j_pos : (0 : ℝ) < (10 : ℝ) ^ j := by positivity
  have hY_sq_lower : 81 / 100 * (100 : ℝ) ^ j ≤ Y ^ 2 := by
    rw [h100_eq_j]
    nlinarith only [hY_lower, h10j_pos]
  have hY_sq_upper : Y ^ 2 ≤ (100 : ℝ) ^ j := by
    rw [h100_eq_j]
    have hY_nn : 0 ≤ Y := by linarith only [hY_lower, h10j_pos]
    nlinarith only [hY_upper, hY_nn]
  have hdist_sq : dist (parabolaPoint i) (parabolaPoint j) ^ 2 = D ^ 2 + Y ^ 2 := by
    rw [dist_sq_eq, parabolaPoint_apply_zero, parabolaPoint_apply_zero,
      parabolaPoint_apply_one, parabolaPoint_apply_one]
    change ((100 : ℝ) ^ i - (100 : ℝ) ^ j) ^ 2 + ((10 : ℝ) ^ i - (10 : ℝ) ^ j) ^ 2 =
      ((100 : ℝ) ^ j - (100 : ℝ) ^ i) ^ 2 + ((10 : ℝ) ^ j - (10 : ℝ) ^ i) ^ 2
    ring
  have hsq_lo : (D + 1 / 4) ^ 2 < dist (parabolaPoint i) (parabolaPoint j) ^ 2 := by
    rw [hdist_sq]
    nlinarith only [hY_sq_lower, hD_upper, hD_pos]
  have hsq_hi : dist (parabolaPoint i) (parabolaPoint j) ^ 2 < (D + 3 / 4) ^ 2 := by
    rw [hdist_sq]
    nlinarith only [hY_sq_upper, hD_lower_frac, hD_pos]
  rw [hcast_d]
  constructor
  · nlinarith only [hsq_lo, hD_pos, dist_nonneg (x := parabolaPoint i) (y := parabolaPoint j)]
  · nlinarith only [hsq_hi, hD_pos, dist_nonneg (x := parabolaPoint i) (y := parabolaPoint j)]

private lemma parabolaPoint_away {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) :
    AwayFromInt (1 / 4) (dist (parabolaPoint i) (parabolaPoint j)) := by
  have hstep : ∀ a b : ℕ, 1 ≤ a → a < b →
      AwayFromInt (1 / 4) (dist (parabolaPoint a) (parabolaPoint b)) := by
    intro a b ha hab k
    obtain ⟨hlo, hhi⟩ := parabolaPoint_dist_bounds ha hab
    set n : ℕ := 100 ^ b - 100 ^ a
    by_cases hk : k ≤ (n : ℤ)
    · have hk' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      have hpos : 0 ≤ dist (parabolaPoint a) (parabolaPoint b) - (k : ℝ) := by
        linarith only [hlo, hk']
      rw [abs_of_nonneg hpos]
      linarith only [hlo, hk']
    · have hk1 : (n : ℤ) + 1 ≤ k := by omega
      have hk1' : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk1
      have hneg : dist (parabolaPoint a) (parabolaPoint b) - (k : ℝ) ≤ 0 := by
        linarith only [hhi, hk1']
      rw [abs_of_nonpos hneg]
      linarith only [hhi, hk1']
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hstep i j hi hlt
  · rw [dist_comm]
    exact hstep j i hj hgt

/-- Quantitative logarithmic lower bound for Erdős Problem #466 with `δ = 1/4`:
whenever `100^m + 1 ≤ X`, the closed disk of radius `X` contains `m` points whose
pairwise distances all stay at least `1/4` away from every integer. -/
theorem erdos_466_quantitative {X : ℝ} (m : ℕ)
    (hm : (100 : ℝ) ^ m + 1 ≤ X) : m ≤ maxPoints X (1 / 4) := by
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.Icc 1 m).image parabolaPoint
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injective _ parabolaPoint_injective, Nat.card_Icc]
    omega
  have hvalid : IsValidConfig X (1 / 4) S := by
    constructor
    · intro p hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_Icc] at hk
      calc ‖parabolaPoint k‖ ≤ (100 : ℝ) ^ k + 1 := parabolaPoint_norm_le k
        _ ≤ (100 : ℝ) ^ m + 1 := by
            have : (100 : ℝ) ^ k ≤ (100 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hk.2
            linarith only [this]
        _ ≤ X := hm
    · intro p hp q hq hpq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      rw [Finset.mem_Icc] at hi hj
      have hij : i ≠ j := fun h => hpq (congrArg parabolaPoint h)
      exact parabolaPoint_away hi.1 hj.1 hij
  exact le_csSup (bddAbove_validConfig_cards (by norm_num)) ⟨S, hcard, hvalid⟩

/-- **JSP-000377 / Erdős Problem #466**:
There exists `δ > 0` such that the maximum number `maxPoints X δ` of points in the
closed disk of radius `X` in `ℝ²` whose pairwise distances all stay at least `δ`
away from every integer tends to `∞` as `X → ∞`. -/
theorem erdos_466 :
    ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun X : ℝ => maxPoints X δ) atTop atTop := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  rw [tendsto_atTop_atTop]
  intro m
  refine ⟨(100 : ℝ) ^ m + 1, fun X hX => erdos_466_quantitative m hX⟩

/-- Real-valued `Tendsto` form of Erdős Problem #466. -/
theorem erdos_466_real :
    ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun X : ℝ => (maxPoints X δ : ℝ)) atTop atTop := by
  obtain ⟨δ, hδ, ht⟩ := erdos_466
  exact ⟨δ, hδ, tendsto_natCast_atTop_atTop.comp ht⟩

end JSP000377
