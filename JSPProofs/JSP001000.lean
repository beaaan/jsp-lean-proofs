import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# JSP-001000 (Erdős Problem #1195) — Clean-Room Lean 4 Formalization

**Problem statement ([Er80, p. 101]; Erdős Problem #1195):**
Let `F : [1, ∞) → [0, ∞)` be a nondecreasing function (tending to `∞`). Then there exists
a measurable set `S ⊂ (0, ∞)` (of infinite measure) such that `x / y` is never an integer
for distinct `x, y ∈ S` and `|S ∩ (0, x)| ≥ F(x)` for all sufficiently large `x`, if and
only if
`∫_1^∞ (F(x) / x²) dx < ∞`.

**Proof architecture (original clean-room formalization following Suan & Terence Tao's
Bohr-set streamlining):**
1. **Forward direction (`⇒`):**
   Define the dyadic shifts `B_k := (2⁻¹)^k • (S ∩ [2^k, 2^(k+1))) ⊆ [1, 2)`.
   Because `S` has no nontrivial integer quotients, the sets `B_k` (`k : ℕ`) are pairwise
   disjoint, so `∑' k, volume (B_k) ≤ volume [1, 2) = 1`. Reordering the finite double sum
   for `∑_{N=1}^M 2⁻ᴺ |S ∩ (0, 2^N)|` yields a uniform bound `≤ 2`, which by monotonicity of
   `F` forces `∑' k, F(2^k) / 2^k < ∞` and hence `IntegrableOn (fun x => F x / x²) (Ici 1)`.
2. **Converse direction (`⇐`):**
   From `IntegrableOn (fun x => F x / x²) (Ici 1)` we deduce `Summable (fun k => F(2^k) / 2^k)`
   and build positive weights `ρ_j` with `∑' j, ρ_j ≤ 1 / 12` dominating `(4 / log 2) * F(2^(j+2)) / 2^j`
   for all large `j`.
   Using Simultaneous Dirichlet Approximation (proved directly from finite pigeonhole with
   arbitrary frequency lower bound `Q₀`), we construct rapidly growing positive integer
   frequencies `q_j ≥ 10` such that `dist(q_j · log₂ m, ℤ) ≤ ρ_j` for all integers
   `2 ≤ m < 2^(j+1)` and `16 * (q_i + 1) / q_j ≤ ρ_i` for all `i < j`.
   Setting
     `E_j := { x ∈ [j, j+1) | dist(q_j x, ℤ) ≤ ρ_j ∧ ∀ j' > j, dist(q_{j'} x, ℤ) > 2 ρ_{j'} }`
   gives `volume (E_j) ≥ ρ_j / 2` and `(⋃ E_j - ⋃ E_j) ∩ {log₂ m | m ≥ 2} = ∅`.
   Exponentiating `S := (fun x => 2^x) '' (⋃ j, E_j)` yields a measurable set `S ⊂ (0, ∞)`
   with no nontrivial integer quotients and `volume (S ∩ [2^j, 2^(j+1))) ≥ (log 2 / 2) * 2^j * ρ_j`
   (by the 1D Jacobian formula), hence `volume (S ∩ (0, x)) ≥ F(x)` for all large `x`.
-/

namespace JSP001000

open MeasureTheory Set Filter
open scoped Topology Pointwise

/-! ### 1. Core Definitions -/

/-- `NoIntQuotient S` asserts that no quotient `x / y` of distinct elements `x, y ∈ S` is an integer. -/
def NoIntQuotient (S : Set ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ m : ℤ, x / y ≠ (m : ℝ)

/-- `NearInt δ y` holds iff `y` lies within distance `δ` of some integer. -/
def NearInt (δ y : ℝ) : Prop :=
  ∃ n : ℤ, |y - (n : ℝ)| ≤ δ

private lemma nearInt_sub {δ₁ δ₂ a b : ℝ} (ha : NearInt δ₁ a) (hb : NearInt δ₂ b) :
    NearInt (δ₁ + δ₂) (a - b) := by
  rcases ha with ⟨m, hm⟩
  rcases hb with ⟨n, hn⟩
  refine ⟨m - n, ?_⟩
  have h : a - b - ((m - n : ℤ) : ℝ) = (a - (m : ℝ)) - (b - (n : ℝ)) := by push_cast; ring
  rw [h]
  calc |a - (m : ℝ) - (b - (n : ℝ))|
      ≤ |a - (m : ℝ)| + |b - (n : ℝ)| := abs_sub _ _
    _ ≤ δ₁ + δ₂ := add_le_add hm hn

private lemma measurableSet_nearInt (δ : ℝ) (q : ℕ) :
    MeasurableSet {x : ℝ | NearInt δ ((q : ℝ) * x)} := by
  have heq : {x : ℝ | NearInt δ ((q : ℝ) * x)} =
      ⋃ n : ℤ, {x : ℝ | |(q : ℝ) * x - (n : ℝ)| ≤ δ} := by
    ext x; simp [NearInt]
  rw [heq]
  refine MeasurableSet.iUnion fun n => ?_
  have hcont : Continuous (fun x : ℝ => |(q : ℝ) * x - (n : ℝ)|) := by fun_prop
  exact isClosed_le hcont continuous_const |>.measurableSet

/-! ### 2. Simultaneous Dirichlet Approximation with Frequency Lower Bound -/

/-- For any finite family `α : ι → ℝ`, accuracy `ε > 0`, and lower bound `Q₀ ≥ 1`, there exists
    an integer `q ≥ Q₀` such that every `q * α i` is within `ε` of an integer. -/
private lemma exists_simultaneous_dirichlet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) {ε : ℝ} (hε : 0 < ε) (Q₀ : ℕ) (_hQ₀ : 1 ≤ Q₀) :
    ∃ q : ℕ, Q₀ ≤ q ∧ ∀ i : ι, NearInt ε ((q : ℝ) * α i) := by
  let M : ℕ := Nat.ceil (1 / ε) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_real : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_inv : 1 / (M : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (M : ℝ) := by
      have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      dsimp only [M]; push_cast; linarith
    rw [div_le_iff₀ hM_real]
    have h2 : 1 ≤ (M : ℝ) * ε := by
      rwa [div_le_iff₀ hε] at h1
    linarith
  let f : Fin (M ^ Fintype.card ι + 1) → (ι → Fin M) := fun k i =>
    let val : ℝ := (M : ℝ) * Int.fract (((k.val * Q₀ : ℕ) : ℝ) * α i)
    ⟨Nat.floor val, by
      have hlt : Int.fract (((k.val * Q₀ : ℕ) : ℝ) * α i) < 1 := Int.fract_lt_one _
      have hval_lt : val < (M : ℝ) := by
        dsimp only [val]; nlinarith
      exact (Nat.floor_lt (by dsimp only [val]; exact mul_nonneg (le_of_lt hM_real) (Int.fract_nonneg _))).mpr hval_lt⟩
  have hcard : Fintype.card (ι → Fin M) < Fintype.card (Fin (M ^ Fintype.card ι + 1)) := by
    simp [Fintype.card_fin]
  obtain ⟨k₁, k₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  -- Order `k₁, k₂` so `a < b`.
  have hlt_or : k₁.val < k₂.val ∨ k₂.val < k₁.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
  have hex : ∃ a b : Fin (M ^ Fintype.card ι + 1), a.val < b.val ∧ f a = f b := by
    rcases hlt_or with h | h
    · exact ⟨k₁, k₂, h, hfeq⟩
    · exact ⟨k₂, k₁, h, hfeq.symm⟩
  obtain ⟨a, b, hab, hfab⟩ := hex
  refine ⟨(b.val - a.val) * Q₀, ?_, ?_⟩
  · have h1 : 1 ≤ b.val - a.val := by omega
    calc Q₀ = 1 * Q₀ := (one_mul Q₀).symm
      _ ≤ (b.val - a.val) * Q₀ := Nat.mul_le_mul_right Q₀ h1
  · intro i
    have hfi : (f a i).val = (f b i).val := congrArg Fin.val (congrFun hfab i)
    set xa : ℝ := ((a.val * Q₀ : ℕ) : ℝ) * α i
    set xb : ℝ := ((b.val * Q₀ : ℕ) : ℝ) * α i
    have hfa_nonneg : 0 ≤ (M : ℝ) * Int.fract xa :=
      mul_nonneg (le_of_lt hM_real) (Int.fract_nonneg xa)
    have hfb_nonneg : 0 ≤ (M : ℝ) * Int.fract xb :=
      mul_nonneg (le_of_lt hM_real) (Int.fract_nonneg xb)
    have hfl_eq : Nat.floor ((M : ℝ) * Int.fract xa) = Nat.floor ((M : ℝ) * Int.fract xb) := hfi
    have ha_lo : (Nat.floor ((M : ℝ) * Int.fract xa) : ℝ) ≤ (M : ℝ) * Int.fract xa :=
      Nat.floor_le hfa_nonneg
    have ha_hi : (M : ℝ) * Int.fract xa < (Nat.floor ((M : ℝ) * Int.fract xa) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hb_lo : (Nat.floor ((M : ℝ) * Int.fract xb) : ℝ) ≤ (M : ℝ) * Int.fract xb :=
      Nat.floor_le hfb_nonneg
    have hb_hi : (M : ℝ) * Int.fract xb < (Nat.floor ((M : ℝ) * Int.fract xb) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [hfl_eq] at ha_lo ha_hi
    have hdiff_M : |(M : ℝ) * (Int.fract xb - Int.fract xa)| ≤ 1 := by
      rw [mul_sub, abs_le]
      constructor <;> linarith
    have hdiff : |Int.fract xb - Int.fract xa| ≤ ε := by
      rw [abs_mul, abs_of_pos hM_real] at hdiff_M
      have h1 : |Int.fract xb - Int.fract xa| ≤ 1 / (M : ℝ) := by
        rw [le_div_iff₀ hM_real]; linarith
      exact le_trans h1 hM_inv
    refine ⟨⌊xb⌋ - ⌊xa⌋, ?_⟩
    have hq_cast : (((b.val - a.val) * Q₀ : ℕ) : ℝ) * α i - ((⌊xb⌋ - ⌊xa⌋ : ℤ) : ℝ) =
        Int.fract xb - Int.fract xa := by
      have hsub : (((b.val - a.val) * Q₀ : ℕ) : ℝ) =
          ((b.val * Q₀ : ℕ) : ℝ) - ((a.val * Q₀ : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hab), Nat.cast_mul, Nat.cast_mul]
        ring
      rw [hsub, sub_mul]
      change xb - xa - ((⌊xb⌋ - ⌊xa⌋ : ℤ) : ℝ) = Int.fract xb - Int.fract xa
      rw [Int.fract, Int.fract]
      push_cast
      ring
    rw [hq_cast]
    exact hdiff

/-! ### 3. Elementary Measure Estimates for 1D Bohr Sets -/

/-- Upper bound on the Lebesgue measure of `[a, b] ∩ {x | dist(q x, ℤ) ≤ δ}`. -/
private lemma volume_Icc_inter_nearInt_le {a b δ : ℝ} (hab : a ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {q : ℕ} (hq : 1 ≤ q) :
    volume (Set.Icc a b ∩ {x : ℝ | NearInt δ ((q : ℝ) * x)}) ≤
      ENNReal.ofReal (2 * δ * (b - a) + 8 * δ / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  let L : ℤ := ⌊(q : ℝ) * a⌋ - 1
  let U : ℤ := ⌊(q : ℝ) * b⌋ + 1
  have hsub : Set.Icc a b ∩ {x : ℝ | NearInt δ ((q : ℝ) * x)} ⊆
      ⋃ n ∈ Finset.Icc L U, Set.Icc (((n : ℝ) - δ) / (q : ℝ)) (((n : ℝ) + δ) / (q : ℝ)) := by
    intro x ⟨⟨hax, hxb⟩, ⟨n, hn⟩⟩
    rw [abs_le] at hn
    have hL : L ≤ n := by
      have h1 : (⌊(q : ℝ) * a⌋ : ℝ) - 1 < (n : ℝ) := by
        have hfl : (⌊(q : ℝ) * a⌋ : ℝ) ≤ (q : ℝ) * a := Int.floor_le _
        have hqa : (q : ℝ) * a ≤ (q : ℝ) * x := mul_le_mul_of_nonneg_left hax (le_of_lt hq_pos)
        linarith
      have h2 : (L : ℝ) < (n : ℝ) := by dsimp only [L]; push_cast; linarith
      exact_mod_cast le_of_lt h2
    have hU : n ≤ U := by
      have h1 : (n : ℝ) < (⌊(q : ℝ) * b⌋ : ℝ) + 2 := by
        have hfl : (q : ℝ) * b < (⌊(q : ℝ) * b⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have hqb : (q : ℝ) * x ≤ (q : ℝ) * b := mul_le_mul_of_nonneg_left hxb (le_of_lt hq_pos)
        linarith
      have h2 : (n : ℝ) < (U : ℝ) + 1 := by dsimp only [U]; push_cast; linarith
      have h3 : n < U + 1 := by exact_mod_cast h2
      omega
    refine Set.mem_iUnion₂.mpr ⟨n, Finset.mem_Icc.mpr ⟨hL, hU⟩, ?_⟩
    constructor
    · rw [div_le_iff₀ hq_pos]; linarith
    · rw [le_div_iff₀ hq_pos]; linarith
  have hcard_le : ((Finset.Icc L U).card : ℝ) ≤ (q : ℝ) * (b - a) + 4 := by
    have hLU : L ≤ U := by
      have h1 : (q : ℝ) * a ≤ (q : ℝ) * b := mul_le_mul_of_nonneg_left hab (le_of_lt hq_pos)
      have h2 : ⌊(q : ℝ) * a⌋ ≤ ⌊(q : ℝ) * b⌋ := Int.floor_mono h1
      dsimp only [L, U]; omega
    have hcard_eq : ((Finset.Icc L U).card : ℤ) = U + 1 - L := by
      rw [Int.card_Icc]
      omega
    have hcard_r : ((Finset.Icc L U).card : ℝ) = (U : ℝ) + 1 - (L : ℝ) := by
      exact_mod_cast hcard_eq
    rw [hcard_r]
    dsimp only [L, U]
    push_cast
    have ha_fl : (q : ℝ) * a - 1 < (⌊(q : ℝ) * a⌋ : ℝ) := by linarith [Int.lt_floor_add_one ((q : ℝ) * a)]
    have hb_fl : (⌊(q : ℝ) * b⌋ : ℝ) ≤ (q : ℝ) * b := Int.floor_le _
    linarith
  calc volume (Set.Icc a b ∩ {x : ℝ | NearInt δ ((q : ℝ) * x)})
      ≤ volume (⋃ n ∈ Finset.Icc L U,
          Set.Icc (((n : ℝ) - δ) / (q : ℝ)) (((n : ℝ) + δ) / (q : ℝ))) := measure_mono hsub
    _ ≤ ∑ n ∈ Finset.Icc L U,
          volume (Set.Icc (((n : ℝ) - δ) / (q : ℝ)) (((n : ℝ) + δ) / (q : ℝ))) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _n ∈ Finset.Icc L U, ENNReal.ofReal (2 * δ / (q : ℝ)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Real.volume_Icc]
        congr 1
        ring
    _ = ((Finset.Icc L U).card : ENNReal) * ENNReal.ofReal (2 * δ / (q : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (((Finset.Icc L U).card : ℝ) * (2 * δ / (q : ℝ))) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (2 * δ * (b - a) + 8 * δ / (q : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal
        have hstep : ((Finset.Icc L U).card : ℝ) * (2 * δ / (q : ℝ)) ≤
            ((q : ℝ) * (b - a) + 4) * (2 * δ / (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
        have heq : ((q : ℝ) * (b - a) + 4) * (2 * δ / (q : ℝ)) =
            2 * δ * (b - a) + 8 * δ / (q : ℝ) := by
          field_simp [ne_of_gt hq_pos]
          ring
        linarith

/-- Lower bound on the Lebesgue measure of the `j`-th Bohr block
    `A_j = [j, j+1) ∩ {x | dist(q x, ℤ) ≤ ρ}` when `q ≥ 10` and `0 < ρ < 1/4`. -/
private lemma volume_bohr_block_ge (j : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4)
    {q : ℕ} (hq : 10 ≤ q) :
    ENNReal.ofReal ((3 : ℝ) / 2 * ρ) ≤
      volume (Set.Ico (j : ℝ) ((j : ℝ) + 1) ∩ {x : ℝ | NearInt ρ ((q : ℝ) * x)}) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  let I : ℕ → Set ℝ := fun k =>
    Set.Icc ((j : ℝ) + ((k : ℝ) - ρ) / (q : ℝ)) ((j : ℝ) + ((k : ℝ) + ρ) / (q : ℝ))
  have hsub : (⋃ k ∈ Finset.Ico 1 q, I k) ⊆
      Set.Ico (j : ℝ) ((j : ℝ) + 1) ∩ {x : ℝ | NearInt ρ ((q : ℝ) * x)} := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨k, hk, hxI⟩
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkq : k < q := (Finset.mem_Ico.mp hk).2
    have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hkq_r : (k : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hkq
    rcases hxI with ⟨hlo, hhi⟩
    constructor
    · constructor
      · have : (0 : ℝ) ≤ ((k : ℝ) - ρ) / (q : ℝ) := div_nonneg (by linarith) (le_of_lt hq_pos)
        linarith
      · have : ((k : ℝ) + ρ) / (q : ℝ) < 1 := by
          rw [div_lt_one hq_pos]; linarith
        linarith
    · refine ⟨(j * q + k : ℕ), ?_⟩
      rw [abs_le]
      have hlo' : (j : ℝ) * (q : ℝ) + (k : ℝ) - ρ ≤ (q : ℝ) * x := by
        have := mul_le_mul_of_nonneg_left hlo (le_of_lt hq_pos)
        have heq : (q : ℝ) * ((j : ℝ) + ((k : ℝ) - ρ) / (q : ℝ)) =
            (j : ℝ) * (q : ℝ) + (k : ℝ) - ρ := by
          field_simp [ne_of_gt hq_pos]; ring
        linarith
      have hhi' : (q : ℝ) * x ≤ (j : ℝ) * (q : ℝ) + (k : ℝ) + ρ := by
        have := mul_le_mul_of_nonneg_left hhi (le_of_lt hq_pos)
        have heq : (q : ℝ) * ((j : ℝ) + ((k : ℝ) + ρ) / (q : ℝ)) =
            (j : ℝ) * (q : ℝ) + (k : ℝ) + ρ := by
          field_simp [ne_of_gt hq_pos]; ring
        linarith
      push_cast
      constructor <;> linarith
  have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 q : Set ℕ) I := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h12 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      have hle : ((k₁ : ℝ) + ρ) / (q : ℝ) < ((k₂ : ℝ) - ρ) / (q : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hq_pos]; linarith
      linarith [hx₁.2, hx₂.1]
    · have h21 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      have hle : ((k₂ : ℝ) + ρ) / (q : ℝ) < ((k₁ : ℝ) - ρ) / (q : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hq_pos]; linarith
      linarith [hx₂.2, hx₁.1]
  have hmeas : ∀ k ∈ Finset.Ico 1 q, MeasurableSet (I k) := fun _ _ => measurableSet_Icc
  calc ENNReal.ofReal ((3 : ℝ) / 2 * ρ)
      ≤ ENNReal.ofReal ((((q - 1 : ℕ) : ℝ)) * (2 * ρ / (q : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        have hq_r : (10 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hsub_r : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ q)
        rw [hsub_r]
        have heq : ((q : ℝ) - 1) * (2 * ρ / (q : ℝ)) - 3 / 2 * ρ =
            ρ * ((q : ℝ) - 4) / (2 * (q : ℝ)) := by
          field_simp [ne_of_gt hq_pos]; ring
        have hpos : 0 ≤ ρ * ((q : ℝ) - 4) / (2 * (q : ℝ)) := by
          apply div_nonneg
          · exact mul_nonneg (le_of_lt hρ0) (by linarith)
          · positivity
        linarith
    _ = ((Finset.Ico 1 q).card : ENNReal) * ENNReal.ofReal (2 * ρ / (q : ℝ)) := by
        rw [Nat.card_Ico, ← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ = ∑ k ∈ Finset.Ico 1 q, volume (I k) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [I]
        rw [Real.volume_Icc]
        congr 1
        ring
    _ = volume (⋃ k ∈ Finset.Ico 1 q, I k) :=
        (measure_biUnion_finset hdisj hmeas).symm
    _ ≤ volume (Set.Ico (j : ℝ) ((j : ℝ) + 1) ∩ {x : ℝ | NearInt ρ ((q : ℝ) * x)}) :=
        measure_mono hsub

/-- Upper bound on the intersection of the `j`-th Bohr block with a higher-frequency excluded
    Bohr set `B_{j'}` when `q ≥ 10` and `q'` satisfies the separation bound `16 (q + 1) / q' ≤ ρ`. -/
private lemma volume_bohr_block_inter_le (j : ℕ) {ρ ρ' : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 4) (hρ'0 : 0 < ρ') (hρ'1 : ρ' < 1 / 4)
    {q q' : ℕ} (hq : 10 ≤ q) (hq' : 1 ≤ q')
    (hsep : 16 * ((q : ℝ) + 1) / (q' : ℝ) ≤ ρ) :
    volume ((Set.Ico (j : ℝ) ((j : ℝ) + 1) ∩ {x : ℝ | NearInt ρ ((q : ℝ) * x)}) ∩
        {x : ℝ | NearInt (2 * ρ') ((q' : ℝ) * x)}) ≤
      ENNReal.ofReal (10 * ρ * ρ') := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by positivity
  let J : ℕ → Set ℝ := fun k =>
    Set.Icc ((j : ℝ) + ((k : ℝ) - ρ) / (q : ℝ)) ((j : ℝ) + ((k : ℝ) + ρ) / (q : ℝ))
  have hcover : Set.Ico (j : ℝ) ((j : ℝ) + 1) ∩ {x : ℝ | NearInt ρ ((q : ℝ) * x)} ⊆
      ⋃ k ∈ Finset.range (q + 1), J k := by
    intro x ⟨⟨hjx, hxj1⟩, ⟨n, hn⟩⟩
    rw [abs_le] at hn
    have hlo_n : ((j * q : ℕ) : ℤ) ≤ n := by
      have h1 : (j : ℝ) * (q : ℝ) - ρ ≤ (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hjx (le_of_lt hq_pos)
        linarith
      have h2 : (((j * q : ℕ) : ℤ) : ℝ) - 1 < (n : ℝ) := by push_cast; linarith
      have h3 : ((j * q : ℕ) : ℤ) - 1 < n := by exact_mod_cast h2
      omega
    have hhi_n : n ≤ ((j * q + q : ℕ) : ℤ) := by
      have h1 : (n : ℝ) ≤ ((j : ℝ) + 1) * (q : ℝ) + ρ := by
        have := mul_le_mul_of_nonneg_left (le_of_lt hxj1) (le_of_lt hq_pos)
        linarith
      have h2 : (n : ℝ) < (((j * q + q : ℕ) : ℤ) : ℝ) + 1 := by push_cast; linarith
      have h3 : n < ((j * q + q : ℕ) : ℤ) + 1 := by exact_mod_cast h2
      omega
    let k : ℕ := (n - ((j * q : ℕ) : ℤ)).toNat
    have hk_eq : (n : ℝ) = (j : ℝ) * (q : ℝ) + (k : ℝ) := by
      have hk_int : (k : ℤ) = n - ((j * q : ℕ) : ℤ) := Int.toNat_of_nonneg (by omega)
      have h : (n : ℤ) = ((j * q : ℕ) : ℤ) + (k : ℤ) := by omega
      exact_mod_cast h
    have hk_lt : k < q + 1 := by
      have hk_int : (k : ℤ) = n - ((j * q : ℕ) : ℤ) := Int.toNat_of_nonneg (by omega)
      omega
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
    constructor
    · rw [← mul_le_mul_iff_right₀ hq_pos]
      have heq : ((j : ℝ) + ((k : ℝ) - ρ) / (q : ℝ)) * (q : ℝ) =
          (j : ℝ) * (q : ℝ) + (k : ℝ) - ρ := by
        field_simp [ne_of_gt hq_pos]; ring
      linarith
    · rw [← mul_le_mul_iff_right₀ hq_pos]
      have heq : ((j : ℝ) + ((k : ℝ) + ρ) / (q : ℝ)) * (q : ℝ) =
          (j : ℝ) * (q : ℝ) + (k : ℝ) + ρ := by
        field_simp [ne_of_gt hq_pos]; ring
      linarith
  have hsub : (Set.Ico (j : ℝ) ((j : ℝ) + 1) ∩ {x : ℝ | NearInt ρ ((q : ℝ) * x)}) ∩
      {x : ℝ | NearInt (2 * ρ') ((q' : ℝ) * x)} ⊆
      ⋃ k ∈ Finset.range (q + 1), (J k ∩ {x : ℝ | NearInt (2 * ρ') ((q' : ℝ) * x)}) := by
    intro x ⟨hxA, hxB⟩
    rcases Set.mem_iUnion₂.mp (hcover hxA) with ⟨k, hk, hxJ⟩
    exact Set.mem_iUnion₂.mpr ⟨k, hk, hxJ, hxB⟩
  calc volume ((Set.Ico (j : ℝ) ((j : ℝ) + 1) ∩ {x : ℝ | NearInt ρ ((q : ℝ) * x)}) ∩
          {x : ℝ | NearInt (2 * ρ') ((q' : ℝ) * x)})
      ≤ volume (⋃ k ∈ Finset.range (q + 1),
          (J k ∩ {x : ℝ | NearInt (2 * ρ') ((q' : ℝ) * x)})) := measure_mono hsub
    _ ≤ ∑ k ∈ Finset.range (q + 1),
          volume (J k ∩ {x : ℝ | NearInt (2 * ρ') ((q' : ℝ) * x)}) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range (q + 1),
          ENNReal.ofReal (4 * ρ' * (2 * ρ / (q : ℝ)) + 16 * ρ' / (q' : ℝ)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hle := volume_Icc_inter_nearInt_le
          (a := (j : ℝ) + ((k : ℝ) - ρ) / (q : ℝ))
          (b := (j : ℝ) + ((k : ℝ) + ρ) / (q : ℝ))
          (δ := 2 * ρ')
          (by rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hq_pos]; linarith)
          (by linarith) (by linarith) hq'
        have hlen : ((j : ℝ) + ((k : ℝ) + ρ) / (q : ℝ)) -
            ((j : ℝ) + ((k : ℝ) - ρ) / (q : ℝ)) = 2 * ρ / (q : ℝ) := by ring
        rw [hlen] at hle
        convert hle using 2
        ring
    _ = ((q + 1 : ℕ) : ENNReal) *
          ENNReal.ofReal (4 * ρ' * (2 * ρ / (q : ℝ)) + 16 * ρ' / (q' : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ENNReal.ofReal (((q + 1 : ℕ) : ℝ) *
          (4 * ρ' * (2 * ρ / (q : ℝ)) + 16 * ρ' / (q' : ℝ))) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (10 * ρ * ρ') := by
        apply ENNReal.ofReal_le_ofReal
        push_cast
        have hq_r : (10 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have hterm1 : ((q : ℝ) + 1) * (4 * ρ' * (2 * ρ / (q : ℝ))) ≤ 9 * ρ * ρ' := by
          have hrat : ((q : ℝ) + 1) / (q : ℝ) ≤ 9 / 8 := by
            rw [div_le_iff₀ hq_pos]; linarith
          have heq : ((q : ℝ) + 1) * (4 * ρ' * (2 * ρ / (q : ℝ))) =
              8 * ρ * ρ' * (((q : ℝ) + 1) / (q : ℝ)) := by
            field_simp [ne_of_gt hq_pos]; ring
          rw [heq]
          have h8 : 0 ≤ 8 * ρ * ρ' := by positivity
          nlinarith
        have hterm2 : ((q : ℝ) + 1) * (16 * ρ' / (q' : ℝ)) ≤ ρ * ρ' := by
          have heq : ((q : ℝ) + 1) * (16 * ρ' / (q' : ℝ)) =
              (16 * ((q : ℝ) + 1) / (q' : ℝ)) * ρ' := by
            field_simp [ne_of_gt hq'_pos]
          rw [heq]
          exact mul_le_mul_of_nonneg_right hsep (le_of_lt hρ'0)
        linarith

/-! ### 4. Terence Tao's Bohr-Set Construction -/

/-- Inductively constructed sequence of positive integer frequencies `q_j ≥ 10` such that:
    1. `16 * (q_i + 1) / q_j ≤ ρ_i` for all `i < j`, and
    2. `dist(q_j * log₂ m, ℤ) ≤ ρ_j` for all integers `2 ≤ m < 2^(j + 1)`. -/
private noncomputable def bohrFreq (ρ : ℕ → ℝ) (hρ_pos : ∀ j, 0 < ρ j) : ℕ → ℕ
  | 0 => 10
  | j + 1 =>
      let prev : Fin (j + 1) → ℕ := fun i => bohrFreq ρ hρ_pos i.val
      let Q₀ : ℕ := 10 + ∑ i : Fin (j + 1), (Nat.ceil (16 * ((prev i : ℝ) + 1) / ρ i.val) + 1)
      let α : Fin (2 ^ (j + 2)) → ℝ := fun m => Real.log ((m.val + 2 : ℕ) : ℝ) / Real.log 2
      Classical.choose (exists_simultaneous_dirichlet α (hρ_pos (j + 1)) Q₀ (by omega))
termination_by j => j

private lemma bohrFreq_ge_ten (ρ : ℕ → ℝ) (hρ_pos : ∀ j, 0 < ρ j) (j : ℕ) :
    10 ≤ bohrFreq ρ hρ_pos j := by
  cases j with
  | zero => simp [bohrFreq]
  | succ j =>
      rw [bohrFreq]
      set prev : Fin (j + 1) → ℕ := fun i => bohrFreq ρ hρ_pos i.val
      set Q₀ : ℕ := 10 + ∑ i : Fin (j + 1), (Nat.ceil (16 * ((prev i : ℝ) + 1) / ρ i.val) + 1)
      have hspec := Classical.choose_spec
        (exists_simultaneous_dirichlet
          (fun m : Fin (2 ^ (j + 2)) => Real.log ((m.val + 2 : ℕ) : ℝ) / Real.log 2)
          (hρ_pos (j + 1)) Q₀ (by omega))
      exact le_trans (by omega : 10 ≤ Q₀) hspec.1

private lemma bohrFreq_sep (ρ : ℕ → ℝ) (hρ_pos : ∀ j, 0 < ρ j) {i j : ℕ} (hij : i < j) :
    16 * ((bohrFreq ρ hρ_pos i : ℝ) + 1) / (bohrFreq ρ hρ_pos j : ℝ) ≤ ρ i := by
  cases j with
  | zero => omega
  | succ j =>
      have hi_lt : i < j + 1 := hij
      rw [bohrFreq]
      set prev : Fin (j + 1) → ℕ := fun t => bohrFreq ρ hρ_pos t.val
      set Q₀ : ℕ := 10 + ∑ t : Fin (j + 1), (Nat.ceil (16 * ((prev t : ℝ) + 1) / ρ t.val) + 1)
      have hspec := Classical.choose_spec
        (exists_simultaneous_dirichlet
          (fun m : Fin (2 ^ (j + 2)) => Real.log ((m.val + 2 : ℕ) : ℝ) / Real.log 2)
          (hρ_pos (j + 1)) Q₀ (by omega))
      set qj := Classical.choose
        (exists_simultaneous_dirichlet
          (fun m : Fin (2 ^ (j + 2)) => Real.log ((m.val + 2 : ℕ) : ℝ) / Real.log 2)
          (hρ_pos (j + 1)) Q₀ (by omega))
      have hterm : Nat.ceil (16 * ((prev ⟨i, hi_lt⟩ : ℝ) + 1) / ρ i) + 1 ≤
          ∑ t : Fin (j + 1), (Nat.ceil (16 * ((prev t : ℝ) + 1) / ρ t.val) + 1) :=
        Finset.single_le_sum (f := fun t : Fin (j + 1) =>
          Nat.ceil (16 * ((prev t : ℝ) + 1) / ρ t.val) + 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i, hi_lt⟩ : Fin (j + 1)))
      have hceil_le : Nat.ceil (16 * ((bohrFreq ρ hρ_pos i : ℝ) + 1) / ρ i) ≤ qj := by
        have h1 : Q₀ ≤ qj := hspec.1
        change Nat.ceil (16 * ((prev ⟨i, hi_lt⟩ : ℝ) + 1) / ρ i) ≤ qj
        omega
      have hqj_pos : (0 : ℝ) < (qj : ℝ) := by
        have : 10 ≤ qj := le_trans (by omega : 10 ≤ Q₀) hspec.1
        positivity
      have hreal : 16 * ((bohrFreq ρ hρ_pos i : ℝ) + 1) / ρ i ≤ (qj : ℝ) := by
        calc 16 * ((bohrFreq ρ hρ_pos i : ℝ) + 1) / ρ i
            ≤ (Nat.ceil (16 * ((bohrFreq ρ hρ_pos i : ℝ) + 1) / ρ i) : ℝ) := Nat.le_ceil _
          _ ≤ (qj : ℝ) := by exact_mod_cast hceil_le
      rw [div_le_iff₀ hqj_pos]
      rw [div_le_iff₀ (hρ_pos i)] at hreal
      linarith

private lemma bohrFreq_dirichlet (ρ : ℕ → ℝ) (hρ_pos : ∀ j, 0 < ρ j)
    (j m : ℕ) (hm2 : 2 ≤ m) (hmlt : m < 2 ^ (j + 1)) :
    NearInt (ρ j) ((bohrFreq ρ hρ_pos j : ℝ) * (Real.log (m : ℝ) / Real.log 2)) := by
  cases j with
  | zero => omega
  | succ j =>
      rw [bohrFreq]
      set prev : Fin (j + 1) → ℕ := fun t => bohrFreq ρ hρ_pos t.val
      set Q₀ : ℕ := 10 + ∑ t : Fin (j + 1), (Nat.ceil (16 * ((prev t : ℝ) + 1) / ρ t.val) + 1)
      have hspec := Classical.choose_spec
        (exists_simultaneous_dirichlet
          (fun t : Fin (2 ^ (j + 2)) => Real.log ((t.val + 2 : ℕ) : ℝ) / Real.log 2)
          (hρ_pos (j + 1)) Q₀ (by omega))
      have hm_sub : m - 2 < 2 ^ (j + 2) := by
        have hlt' : m < 2 ^ (j + 2) := hmlt
        omega
      have h := hspec.2 ⟨m - 2, hm_sub⟩
      have hm_eq : m - 2 + 2 = m := by omega
      simpa [hm_eq] using h

/-- **Terence Tao's Bohr-Set Proposition (Exponentiated Form):**
    Given positive weights `ρ : ℕ → ℝ` with `Summable ρ` and `∑' j, ρ j ≤ 1 / 12`, there exists
    a measurable set `S ⊆ (0, ∞)` with no nontrivial integer quotients such that for every
    `j : ℕ`, `volume (S ∩ [2^j, 2^(j+1))) ≥ (log 2 / 2) * 2^j * ρ_j`. -/
private lemma exists_noIntQuotient_set_of_weights (ρ : ℕ → ℝ)
    (hρ_pos : ∀ j, 0 < ρ j) (hρ_sum : Summable ρ) (hρ_le : ∑' j, ρ j ≤ 1 / 12) :
    ∃ S : Set ℝ,
      S ⊆ Set.Ioi 0 ∧
      MeasurableSet S ∧
      NoIntQuotient S ∧
      ∀ j : ℕ, ENNReal.ofReal ((Real.log 2 / 2) * (2 : ℝ) ^ j * ρ j) ≤
        volume (S ∩ Set.Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))) := by
  have hρ_nonneg : ∀ j, 0 ≤ ρ j := fun j => le_of_lt (hρ_pos j)
  have hρ_lt : ∀ j, ρ j < 1 / 4 := by
    intro j
    have hle : ρ j ≤ ∑' i, ρ i := hρ_sum.le_tsum j (fun i _ => hρ_nonneg i)
    linarith
  let q : ℕ → ℕ := bohrFreq ρ hρ_pos
  let A : ℕ → Set ℝ := fun j =>
    Set.Ico (j : ℝ) ((j : ℝ) + 1) ∩ {x : ℝ | NearInt (ρ j) ((q j : ℝ) * x)}
  let B : ℕ → Set ℝ := fun j => {x : ℝ | NearInt (2 * ρ j) ((q j : ℝ) * x)}
  let E : ℕ → Set ℝ := fun j => A j \ ⋃ (j' : ℕ) (_ : j < j'), B j'
  have hmeas_A : ∀ j, MeasurableSet (A j) := fun j =>
    measurableSet_Ico.inter (measurableSet_nearInt (ρ j) (q j))
  have hmeas_B : ∀ j, MeasurableSet (B j) := fun j =>
    measurableSet_nearInt (2 * ρ j) (q j)
  have hmeas_E : ∀ j, MeasurableSet (E j) := fun j =>
    (hmeas_A j).diff (MeasurableSet.iUnion fun j' => MeasurableSet.iUnion fun _ => hmeas_B j')
  -- 1. Lower bound on `volume (E j) ≥ ρ j / 2`.
  have hvol_E : ∀ j, ENNReal.ofReal (ρ j / 2) ≤ volume (E j) := by
    intro j
    have hA_ge : ENNReal.ofReal ((3 : ℝ) / 2 * ρ j) ≤ volume (A j) :=
      volume_bohr_block_ge j (hρ_pos j) (hρ_lt j) (bohrFreq_ge_ten ρ hρ_pos j)
    let U : Set ℝ := ⋃ (j' : ℕ) (_ : j < j'), (A j ∩ B j')
    have hE_eq : E j = A j \ U := by
      ext x
      simp only [E, U, Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · rintro ⟨hA, hnot⟩
        exact ⟨hA, fun ⟨i, hi, _, hB⟩ => hnot ⟨i, hi, hB⟩⟩
      · rintro ⟨hA, hnot⟩
        exact ⟨hA, fun ⟨i, hi, hB⟩ => hnot ⟨i, hi, hA, hB⟩⟩
    have hU_sub : U ⊆ A j := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨_, _, hxA, _⟩
      exact hxA
    have hU_le : volume U ≤ ENNReal.ofReal ((5 : ℝ) / 6 * ρ j) := by
      calc volume U
          ≤ ∑' j' : ℕ, volume (⋃ (_ : j < j'), A j ∩ B j') := measure_iUnion_le _
        _ ≤ ∑' j' : ℕ, ENNReal.ofReal (10 * ρ j * ρ j') := by
            refine ENNReal.tsum_le_tsum fun j' => ?_
            by_cases hlt : j < j'
            · simp only [hlt, Set.iUnion_true]
              have hq'_ge : 1 ≤ q j' := le_trans (by omega : 1 ≤ 10) (bohrFreq_ge_ten ρ hρ_pos j')
              exact volume_bohr_block_inter_le j (hρ_pos j) (hρ_lt j) (hρ_pos j') (hρ_lt j')
                (bohrFreq_ge_ten ρ hρ_pos j) hq'_ge
                (bohrFreq_sep ρ hρ_pos hlt)
            · simp [hlt]
        _ = ENNReal.ofReal (∑' j' : ℕ, 10 * ρ j * ρ j') := by
            have hsum_mul : Summable (fun j' => 10 * ρ j * ρ j') := hρ_sum.mul_left _
            rw [ENNReal.ofReal_tsum_of_nonneg
              (fun j' => mul_nonneg (mul_nonneg (by norm_num) (hρ_nonneg j)) (hρ_nonneg j')) hsum_mul]
        _ ≤ ENNReal.ofReal ((5 : ℝ) / 6 * ρ j) := by
            apply ENNReal.ofReal_le_ofReal
            rw [tsum_mul_left]
            have h1 : 10 * ρ j * ∑' j', ρ j' ≤ 10 * ρ j * (1 / 12) :=
              mul_le_mul_of_nonneg_left hρ_le (mul_nonneg (by norm_num) (hρ_nonneg j))
            linarith
    have hU_fin : volume U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hU_le
    have hmeas_U : MeasurableSet U :=
      MeasurableSet.iUnion fun j' => MeasurableSet.iUnion fun _ => (hmeas_A j).inter (hmeas_B j')
    rw [hE_eq, measure_sdiff hU_sub hmeas_U.nullMeasurableSet hU_fin]
    have hsub_ge : ENNReal.ofReal (ρ j / 2) + volume U ≤ volume (A j) := by
      calc ENNReal.ofReal (ρ j / 2) + volume U
          ≤ ENNReal.ofReal (ρ j / 2) + ENNReal.ofReal ((5 : ℝ) / 6 * ρ j) := by gcongr
        _ = ENNReal.ofReal (ρ j / 2 + (5 : ℝ) / 6 * ρ j) := by
            rw [← ENNReal.ofReal_add (by linarith [hρ_pos j]) (by linarith [hρ_pos j])]
        _ ≤ ENNReal.ofReal ((3 : ℝ) / 2 * ρ j) := by
            apply ENNReal.ofReal_le_ofReal; linarith [hρ_pos j]
        _ ≤ volume (A j) := hA_ge
    exact ENNReal.le_sub_of_add_le_right hU_fin hsub_ge
  -- 2. Difference avoidance: `(⋃ E_j - ⋃ E_j) ∩ {log₂ m | m ≥ 2} = ∅`.
  let Eall : Set ℝ := ⋃ j : ℕ, E j
  have hmeas_Eall : MeasurableSet Eall := MeasurableSet.iUnion hmeas_E
  have hno_diff : ∀ x ∈ Eall, ∀ x' ∈ Eall, ∀ m : ℕ, 2 ≤ m →
      x' - x ≠ Real.log (m : ℝ) / Real.log 2 := by
    intro x hx x' hx' m hm2 hdiff
    rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
    rcases Set.mem_iUnion.mp hx' with ⟨j', hx'j'⟩
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogm_ge : 1 ≤ Real.log (m : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos, one_mul]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
    have hxj_lo : (j : ℝ) ≤ x := hxj.1.1.1
    have hxj_hi : x < (j : ℝ) + 1 := hxj.1.1.2
    have hx'j'_lo : (j' : ℝ) ≤ x' := hx'j'.1.1.1
    have hx'j'_hi : x' < (j' : ℝ) + 1 := hx'j'.1.1.2
    have hjj' : j < j' := by
      by_contra hge
      have hle : (j' : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.le_of_not_lt hge
      linarith
    have hmlt : m < 2 ^ (j' + 1) := by
      have hlt_real : Real.log (m : ℝ) < ((j' + 1 : ℕ) : ℝ) * Real.log 2 := by
        have h1 : x' - x < (j' : ℝ) + 1 := by
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith
        rw [hdiff, div_lt_iff₀ hlog2_pos] at h1
        push_cast; linarith
      have hlog_pow : ((j' + 1 : ℕ) : ℝ) * Real.log 2 = Real.log (((2 ^ (j' + 1) : ℕ) : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      rw [hlog_pow] at hlt_real
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hpow_pos : (0 : ℝ) < ((2 ^ (j' + 1) : ℕ) : ℝ) := by positivity
      have hlt_r : (m : ℝ) < ((2 ^ (j' + 1) : ℕ) : ℝ) :=
        (Real.log_lt_log_iff hm_pos hpow_pos).mp hlt_real
      exact_mod_cast hlt_r
    have hdir : NearInt (ρ j') ((q j' : ℝ) * (Real.log (m : ℝ) / Real.log 2)) :=
      bohrFreq_dirichlet ρ hρ_pos j' m hm2 hmlt
    have hx'_near : NearInt (ρ j') ((q j' : ℝ) * x') := hx'j'.1.2
    have hx_near : NearInt (2 * ρ j') ((q j' : ℝ) * x) := by
      have heq : (q j' : ℝ) * x =
          (q j' : ℝ) * x' - (q j' : ℝ) * (Real.log (m : ℝ) / Real.log 2) := by
        rw [← hdiff]; ring
      rw [heq, show 2 * ρ j' = ρ j' + ρ j' by ring]
      exact nearInt_sub hx'_near hdir
    exact hxj.2 (Set.mem_iUnion₂.mpr ⟨j', hjj', hx_near⟩)
  -- 3. Exponentiate `S := (fun x => 2^x) '' Eall`.
  let exp2 : ℝ → ℝ := fun x => (2 : ℝ) ^ x
  let log2 : ℝ → ℝ := fun y => Real.log y / Real.log 2
  let S : Set ℝ := exp2 '' Eall
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp2_pos : ∀ x : ℝ, 0 < exp2 x := fun x => Real.rpow_pos_of_pos (by norm_num) x
  have hlog2_exp2 : ∀ x : ℝ, log2 (exp2 x) = x := by
    intro x
    dsimp only [exp2, log2]
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    field_simp [ne_of_gt hlog2_pos]
  have hexp2_log2 : ∀ {y : ℝ}, 0 < y → exp2 (log2 y) = y := by
    intro y hy
    dsimp only [exp2, log2]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : Real.log 2 * (Real.log y / Real.log 2) = Real.log y := by
      field_simp [ne_of_gt hlog2_pos]
    rw [this, Real.exp_log hy]
  have hS_pos : S ⊆ Set.Ioi 0 := by
    rintro y ⟨x, _, rfl⟩
    exact hexp2_pos x
  have hS_eq : S = Set.Ioi 0 ∩ log2 ⁻¹' Eall := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hexp2_pos x, by simp only [Set.mem_preimage, hlog2_exp2]; exact hx⟩
    · rintro ⟨hy, hlog⟩
      exact ⟨log2 y, hlog, hexp2_log2 hy⟩
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    have hmeas_log2 : Measurable log2 := Real.measurable_log.div_const (Real.log 2)
    exact measurableSet_Ioi.inter (hmeas_log2 hmeas_Eall)
  have hS_noInt : NoIntQuotient S := by
    intro y₁ hy₁ y₂ hy₂ hne m hdiv
    rcases hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases hy₂ with ⟨x₂, hx₂, rfl⟩
    have hdiv_eq : exp2 (x₁ - x₂) = (m : ℝ) := by
      dsimp only [exp2] at hdiv ⊢
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      exact hdiv
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by rw [← hdiv_eq]; exact hexp2_pos _
    have hm_pos : 0 < m := by exact_mod_cast hm_pos_r
    by_cases hm1 : m = 1
    · rw [hm1] at hdiv_eq
      have hx_eq : x₁ - x₂ = 0 := by
        have := congrArg log2 hdiv_eq
        rw [hlog2_exp2] at this
        simp [log2] at this
        exact this
      have : x₁ = x₂ := sub_eq_zero.mp hx_eq
      exact hne (by rw [this])
    · have hm2 : 2 ≤ m.toNat := by omega
      have hdiff : x₁ - x₂ = Real.log (m.toNat : ℝ) / Real.log 2 := by
        have hm_nat : (m.toNat : ℝ) = (m : ℝ) := by
          have : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hm_pos)
          exact_mod_cast this
        have := congrArg log2 hdiv_eq
        rw [hlog2_exp2] at this
        dsimp only [log2] at this
        rwa [hm_nat]
      exact hno_diff x₂ hx₂ x₁ hx₁ m.toNat hm2 hdiff
  -- 4. Jacobian measure lower bound on each dyadic shell `[2^j, 2^(j+1))`.
  have hS_vol : ∀ j : ℕ, ENNReal.ofReal ((Real.log 2 / 2) * (2 : ℝ) ^ j * ρ j) ≤
      volume (S ∩ Set.Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))) := by
    intro j
    have hsub_img : exp2 '' E j ⊆ S ∩ Set.Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)) := by
      rintro y ⟨x, hx, rfl⟩
      refine ⟨⟨x, Set.mem_iUnion.mpr ⟨j, hx⟩, rfl⟩, ?_⟩
      have hlo : (j : ℝ) ≤ x := hx.1.1.1
      have hhi : x < (j : ℝ) + 1 := hx.1.1.2
      dsimp only [exp2]
      constructor
      · rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo
      · rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
        exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hhi
    have hderiv : ∀ x ∈ E j, HasDerivWithinAt exp2 (Real.log 2 * exp2 x) (E j) x := by
      intro x _
      have hexp_eq : exp2 = fun t => Real.exp (Real.log 2 * t) := by
        ext t; dsimp only [exp2]; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : HasDerivAt (fun t => Real.exp (Real.log 2 * t))
          (Real.exp (Real.log 2 * x) * (Real.log 2 * 1)) x :=
        ((hasDerivAt_id x).const_mul (Real.log 2)).exp
      rw [hexp_eq]
      have hval : Real.exp (Real.log 2 * x) * (Real.log 2 * 1) =
          Real.log 2 * Real.exp (Real.log 2 * x) := by ring
      rw [hval] at h1
      exact h1.hasDerivWithinAt
    have hinj : Set.InjOn exp2 (E j) := by
      intro x₁ _ x₂ _ hEq
      have := congrArg log2 hEq
      rwa [hlog2_exp2, hlog2_exp2] at this
    have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
      (hmeas_E j) hderiv hinj (fun _ => 1)
    simp only [MeasureTheory.setLIntegral_one, mul_one] at hjac
    have hlower : ∫⁻ x in E j, ENNReal.ofReal (Real.log 2 * (2 : ℝ) ^ j) ≤
        ∫⁻ x in E j, ENNReal.ofReal |Real.log 2 * exp2 x| := by
      refine MeasureTheory.setLIntegral_mono' (hmeas_E j) fun x hx => ?_
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_pos (mul_pos hlog2_pos (hexp2_pos x))]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hlog2_pos)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hx.1.1.1
    rw [MeasureTheory.setLIntegral_const] at hlower
    calc ENNReal.ofReal ((Real.log 2 / 2) * (2 : ℝ) ^ j * ρ j)
        = ENNReal.ofReal (Real.log 2 * (2 : ℝ) ^ j) * ENNReal.ofReal (ρ j / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (Real.log 2 * (2 : ℝ) ^ j) * volume (E j) := by
          gcongr; exact hvol_E j
      _ ≤ volume (exp2 '' E j) := by rw [hjac]; exact hlower
      _ ≤ volume (S ∩ Set.Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))) := measure_mono hsub_img
  exact ⟨S, hS_pos, hS_meas, hS_noInt, hS_vol⟩

/-! ### 5. Forward Dyadic Shift Bound & Integral Equivalence -/

/-- Forward dyadic bound: for any measurable `S ⊆ (0, ∞)` with no nontrivial integer quotients,
    every partial sum `∑_{N=1}^M |S ∩ (0, 2^N)| / 2^N` is at most `2`. -/
private lemma dyadic_partial_sum_le_two {S : Set ℝ} (hS_pos : S ⊆ Set.Ioi 0)
    (hS_meas : MeasurableSet S) (hS_noInt : NoIntQuotient S) (M : ℕ) :
    ∑ N ∈ Finset.Ico 1 (M + 1),
        (volume (S ∩ Set.Ioo 0 ((2 : ℝ) ^ N))).toReal / (2 : ℝ) ^ N ≤ 2 := by
  let D : ℕ → Set ℝ := fun k => S ∩ Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))
  let B : ℕ → Set ℝ := fun k => ((2 : ℝ) ^ (-(k : ℤ))) • D k
  have hmeas_D : ∀ k, MeasurableSet (D k) := fun k => hS_meas.inter measurableSet_Ico
  have hB_sub : ∀ k, B k ⊆ Set.Ico (1 : ℝ) 2 := by
    intro k u hu
    rcases hu with ⟨t, ⟨_, hlo, hhi⟩, rfl⟩
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hinv : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    change (2 : ℝ) ^ (-(k : ℤ)) * t ∈ Set.Ico 1 2
    rw [hinv]
    constructor
    · rw [inv_mul_eq_div, one_le_div hpow_pos]; exact hlo
    · rw [inv_mul_eq_div, div_lt_iff₀ hpow_pos]
      simpa [pow_succ, mul_comm] using hhi
  have hB_disj : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro u hui huj
    rcases hui with ⟨ti, ⟨htiS, hti_lo, _⟩, rfl⟩
    rcases huj with ⟨tj, ⟨htjS, _, _⟩, hteq⟩
    have hinv_i : (2 : ℝ) ^ (-(i : ℤ)) = ((2 : ℝ) ^ i)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hinv_j : (2 : ℝ) ^ (-(j : ℤ)) = ((2 : ℝ) ^ j)⁻¹ := by rw [zpow_neg, zpow_natCast]
    change (2 : ℝ) ^ (-(j : ℤ)) * tj = (2 : ℝ) ^ (-(i : ℤ)) * ti at hteq
    rw [hinv_i, hinv_j] at hteq
    have hpi : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    have hpj : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hti_pos : 0 < ti := hS_pos htiS
    have htj_pos : 0 < tj := hS_pos htjS
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hratio : tj / ti = ((2 ^ (j - i) : ℕ) : ℝ) := by
        have h1 : tj = (2 : ℝ) ^ (j - i) * ti := by
          have hpow : (2 : ℝ) ^ j = (2 : ℝ) ^ (j - i) * (2 : ℝ) ^ i := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
          have hmul : tj * (2 : ℝ) ^ i = ti * (2 : ℝ) ^ j := by
            field_simp [ne_of_gt hpi, ne_of_gt hpj] at hteq
            linarith
          rw [hpow] at hmul
          have : (tj - (2 : ℝ) ^ (j - i) * ti) * (2 : ℝ) ^ i = 0 := by linarith
          have := (mul_eq_zero.mp this).resolve_right (ne_of_gt hpi)
          linarith
        rw [h1, mul_div_cancel_right₀ _ (ne_of_gt hti_pos)]
        norm_cast
      have hne : tj ≠ ti := by
        intro hEq; rw [hEq, div_self (ne_of_gt hti_pos)] at hratio
        have hge2 : (2 : ℝ) ≤ ((2 ^ (j - i) : ℕ) : ℝ) := by
          have : 2 ≤ 2 ^ (j - i) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        linarith
      exact hS_noInt tj htjS ti htiS hne (2 ^ (j - i) : ℕ) (by simpa using hratio)
    · have hratio : ti / tj = ((2 ^ (i - j) : ℕ) : ℝ) := by
        have h1 : ti = (2 : ℝ) ^ (i - j) * tj := by
          have hpow : (2 : ℝ) ^ i = (2 : ℝ) ^ (i - j) * (2 : ℝ) ^ j := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hgt)]
          have hmul : tj * (2 : ℝ) ^ i = ti * (2 : ℝ) ^ j := by
            field_simp [ne_of_gt hpi, ne_of_gt hpj] at hteq
            linarith
          rw [hpow] at hmul
          have : (ti - (2 : ℝ) ^ (i - j) * tj) * (2 : ℝ) ^ j = 0 := by linarith
          have := (mul_eq_zero.mp this).resolve_right (ne_of_gt hpj)
          linarith
        rw [h1, mul_div_cancel_right₀ _ (ne_of_gt htj_pos)]
        norm_cast
      have hne : ti ≠ tj := by
        intro hEq; rw [hEq, div_self (ne_of_gt htj_pos)] at hratio
        have hge2 : (2 : ℝ) ≤ ((2 ^ (i - j) : ℕ) : ℝ) := by
          have : 2 ≤ 2 ^ (i - j) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (i - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        linarith
      exact hS_noInt ti htiS tj htjS hne (2 ^ (i - j) : ℕ) (by simpa using hratio)
  have hB_meas : ∀ k, MeasurableSet (B k) := by
    intro k
    have hB_eq : B k = (fun u : ℝ => (2 : ℝ) ^ k * u) ⁻¹' D k := by
      ext u
      simp only [B, Set.mem_smul_set, smul_eq_mul, Set.mem_preimage]
      have hpk : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hinv : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by rw [zpow_neg, zpow_natCast]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [hinv]
        have : (2 : ℝ) ^ k * (((2 : ℝ) ^ k)⁻¹ * t) = t := by field_simp [hpk]
        rwa [this]
      · intro hu
        refine ⟨(2 : ℝ) ^ k * u, hu, ?_⟩
        rw [hinv]
        field_simp [hpk]
    rw [hB_eq]
    exact (measurable_const_mul ((2 : ℝ) ^ k)) (hmeas_D k)
  have hB_vol : ∀ k, volume (B k) = ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹) * volume (D k) := by
    intro k
    dsimp only [B]
    rw [MeasureTheory.Measure.addHaar_smul, Module.finrank_self, pow_one, zpow_neg, zpow_natCast,
      abs_of_pos (by positivity)]
  have hD_fin : ∀ k, volume (D k) ≠ ⊤ := by
    intro k
    refine ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  have hB_fin : ∀ k, volume (B k) ≠ ⊤ := by
    intro k
    rw [hB_vol k]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hD_fin k)
  have hsum_B_le_one : ∑ k ∈ Finset.range M, (volume (B k)).toReal ≤ 1 := by
    have h1 : ∑ k ∈ Finset.range M, volume (B k) ≤ volume (Set.Ico (1 : ℝ) 2) := by
      rw [← measure_biUnion_finset (hB_disj.set_pairwise _) (fun k _ => hB_meas k)]
      exact measure_mono (Set.iUnion₂_subset fun k _ => hB_sub k)
    rw [Real.volume_Ico, show (2 : ℝ) - 1 = 1 by ring, ENNReal.ofReal_one] at h1
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
    rw [ENNReal.toReal_sum (fun k _ => hB_fin k), ENNReal.toReal_one] at h2
    exact h2
  -- Bound each `|S ∩ (0, 2^N)| ≤ 1 + ∑_{k < N} 2^k * |B k|`.
  have hshell : ∀ N : ℕ,
      (volume (S ∩ Set.Ioo 0 ((2 : ℝ) ^ N))).toReal ≤
        1 + ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * (volume (B k)).toReal := by
    intro N
    have hsub : S ∩ Set.Ioo 0 ((2 : ℝ) ^ N) ⊆
        Set.Ioo (0 : ℝ) 1 ∪ ⋃ k ∈ Finset.range N, D k := by
      intro x ⟨hxS, hx0, hxN⟩
      by_cases hx1 : x < 1
      · exact Or.inl ⟨hx0, hx1⟩
      · right
        push Not at hx1
        -- Pick `k = ⌊log₂ x⌋₊ < N`.
        let k : ℕ := Nat.floor (Real.log x / Real.log 2)
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlogx_nonneg : 0 ≤ Real.log x / Real.log 2 :=
          div_nonneg (Real.log_nonneg hx1) (le_of_lt hlog2_pos)
        have hk_lo : (2 : ℝ) ^ k ≤ x := by
          have h1 : (k : ℝ) ≤ Real.log x / Real.log 2 := Nat.floor_le hlogx_nonneg
          rw [le_div_iff₀ hlog2_pos] at h1
          have h2 : Real.log ((2 : ℝ) ^ k) ≤ Real.log x := by rw [Real.log_pow]; linarith
          exact (Real.log_le_log_iff (by positivity) hx0).mp h2
        have hk_hi : x < (2 : ℝ) ^ (k + 1) := by
          have h1 : Real.log x / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
          rw [div_lt_iff₀ hlog2_pos] at h1
          have h2 : Real.log x < Real.log ((2 : ℝ) ^ (k + 1)) := by
            rw [Real.log_pow]; push_cast; linarith
          exact (Real.log_lt_log_iff hx0 (by positivity)).mp h2
        have hk_lt : k < N := by
          by_contra hge
          have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ k :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_lt hge)
          linarith
        exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, hxS, hk_lo, hk_hi⟩
    have hvol_le : volume (S ∩ Set.Ioo 0 ((2 : ℝ) ^ N)) ≤
        volume (Set.Ioo (0 : ℝ) 1) + ∑ k ∈ Finset.range N, volume (D k) := by
      calc volume (S ∩ Set.Ioo 0 ((2 : ℝ) ^ N))
          ≤ volume (Set.Ioo (0 : ℝ) 1 ∪ ⋃ k ∈ Finset.range N, D k) := measure_mono hsub
        _ ≤ volume (Set.Ioo (0 : ℝ) 1) + volume (⋃ k ∈ Finset.range N, D k) :=
            measure_union_le _ _
        _ ≤ volume (Set.Ioo (0 : ℝ) 1) + ∑ k ∈ Finset.range N, volume (D k) := by
            gcongr; exact measure_biUnion_finset_le _ _
    have hrhs_fin : volume (Set.Ioo (0 : ℝ) 1) + ∑ k ∈ Finset.range N, volume (D k) ≠ ⊤ := by
      refine ENNReal.add_ne_top.mpr ⟨by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top,
        ENNReal.sum_ne_top.mpr (fun k _ => hD_fin k)⟩
    have htoReal := ENNReal.toReal_mono hrhs_fin hvol_le
    rw [ENNReal.toReal_add (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (ENNReal.sum_ne_top.mpr (fun k _ => hD_fin k)),
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
      ENNReal.toReal_sum (fun k _ => hD_fin k)] at htoReal
    refine le_trans htoReal ?_
    gcongr with k _
    have h1 := congrArg ENNReal.toReal (hB_vol k)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    have hpow_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h2 : (volume (D k)).toReal = (2 : ℝ) ^ k * (volume (B k)).toReal := by
      rw [h1]; field_simp [hpow_ne]
    exact le_of_eq h2
  -- Now sum over `N ∈ Finset.Ico 1 (M + 1)` and swap the finite double sum!
  have hgeom_one : ∑ N ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / (2 : ℝ) ^ N ≤ 1 := by
    have h1 : ∑ N ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / (2 : ℝ) ^ N =
        ∑ j ∈ Finset.range M, ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ j := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_comm 1 j, pow_succ, one_div, mul_inv, ← inv_pow, ← one_div]
      ring
    rw [h1, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
    have hnonneg : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ M := by positivity
    have heq : (1 : ℝ) / 2 * (((1 : ℝ) / 2) ^ M - 1) / ((1 : ℝ) / 2 - 1) =
        1 - ((1 : ℝ) / 2) ^ M := by ring
    have heq2 : (1 : ℝ) / 2 * ((((1 : ℝ) / 2) ^ M - 1) / ((1 : ℝ) / 2 - 1)) =
        1 - ((1 : ℝ) / 2) ^ M := by ring
    linarith
  calc ∑ N ∈ Finset.Ico 1 (M + 1),
          (volume (S ∩ Set.Ioo 0 ((2 : ℝ) ^ N))).toReal / (2 : ℝ) ^ N
      ≤ ∑ N ∈ Finset.Ico 1 (M + 1),
          (1 + ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * (volume (B k)).toReal) / (2 : ℝ) ^ N := by
        refine Finset.sum_le_sum fun N _ =>
          div_le_div_of_nonneg_right (hshell N) (by positivity)
    _ = (∑ N ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / (2 : ℝ) ^ N) +
        ∑ N ∈ Finset.Ico 1 (M + 1),
          ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * (volume (B k)).toReal / (2 : ℝ) ^ N := by
        simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_div]
    _ = (∑ N ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / (2 : ℝ) ^ N) +
        ∑ k ∈ Finset.range M, (volume (B k)).toReal *
          ∑ N ∈ Finset.Ico (k + 1) (M + 1), (2 : ℝ) ^ k / (2 : ℝ) ^ N := by
        congr 1
        have hswap :
            ∑ N ∈ Finset.Ico 1 (M + 1),
              ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * (volume (B k)).toReal / (2 : ℝ) ^ N =
            ∑ k ∈ Finset.range M,
              ∑ N ∈ Finset.Ico (k + 1) (M + 1),
                (2 : ℝ) ^ k * (volume (B k)).toReal / (2 : ℝ) ^ N := by
          have hl :
              ∑ N ∈ Finset.Ico 1 (M + 1),
                ∑ k ∈ Finset.range N, (2 : ℝ) ^ k * (volume (B k)).toReal / (2 : ℝ) ^ N =
              ∑ N ∈ Finset.Ico 1 (M + 1),
                ∑ k ∈ Finset.range M,
                  if k < N then (2 : ℝ) ^ k * (volume (B k)).toReal / (2 : ℝ) ^ N else 0 := by
            refine Finset.sum_congr rfl fun N hN => ?_
            have hNM : N ≤ M := by have := (Finset.mem_Ico.mp hN).2; omega
            rw [← Finset.sum_filter]
            congr 1
            ext k
            simp only [Finset.mem_range, Finset.mem_filter]
            omega
          rw [hl, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext N
          simp only [Finset.mem_Ico, Finset.mem_filter]
          omega
        rw [hswap]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun N _ => ?_
        ring
    _ ≤ 1 + ∑ k ∈ Finset.range M, (volume (B k)).toReal * 1 := by
        refine add_le_add hgeom_one (Finset.sum_le_sum fun k hk => ?_)
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hkM : k < M := Finset.mem_range.mp hk
        have hinner : ∑ N ∈ Finset.Ico (k + 1) (M + 1), (2 : ℝ) ^ k / (2 : ℝ) ^ N =
            ∑ j ∈ Finset.range (M - k), ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ j := by
          rw [Finset.sum_Ico_eq_sum_range]
          have hsub_eq : M + 1 - (k + 1) = M - k := by omega
          rw [hsub_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hexp : (2 : ℝ) ^ (k + 1 + j) = (2 : ℝ) ^ k * (2 * (2 : ℝ) ^ j) := by
            rw [pow_add, pow_succ]; ring
          rw [hexp]
          have hpk : (2 : ℝ) ^ k ≠ 0 := by positivity
          have hpj : (2 : ℝ) ^ j ≠ 0 := by positivity
          have hinv : ((1 : ℝ) / 2) ^ j * (2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
          field_simp [hpk, hpj]
          linarith
        rw [hinner, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
        have hnonneg : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (M - k) := by positivity
        have heq2 : (1 : ℝ) / 2 * ((((1 : ℝ) / 2) ^ (M - k) - 1) / ((1 : ℝ) / 2 - 1)) =
            1 - ((1 : ℝ) / 2) ^ (M - k) := by ring
        linarith
    _ ≤ 2 := by
        simp only [mul_one]
        linarith

/-- For a nondecreasing nonneg function `F` on `[1, ∞)`, integrability of `F(x) / x²` on `[1, ∞)`
    is equivalent to convergence of the dyadic series `∑' k, F(2^k) / 2^k`. -/
private lemma integrableOn_div_sq_iff_summable_dyadic {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Ici 1)) (hnonneg : ∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ F x) :
    IntegrableOn (fun x : ℝ => F x / x ^ 2) (Set.Ici 1) volume ↔
      Summable (fun k : ℕ => F ((2 : ℝ) ^ k) / (2 : ℝ) ^ k) := by
  have hmeas_F : Measurable (fun x : ℝ => if 1 ≤ x then F x else 0) := by
    apply Monotone.measurable
    intro a b hab
    dsimp only
    by_cases ha : 1 ≤ a
    · have hb : 1 ≤ b := le_trans ha hab
      rw [ite_eq_left_iff.mpr (fun h => (h ha).elim), ite_eq_left_iff.mpr (fun h => (h hb).elim)]
      exact hmono ha hb hab
    · rw [ite_eq_right_iff.mpr (fun h => (ha h).elim)]
      by_cases hb : 1 ≤ b
      · rw [ite_eq_left_iff.mpr (fun h => (h hb).elim)]
        exact hnonneg b hb
      · rw [ite_eq_right_iff.mpr (fun h => (hb h).elim)]
  have haesm : AEStronglyMeasurable (fun x : ℝ => F x / x ^ 2) (volume.restrict (Set.Ici 1)) := by
    have hmeas_g : Measurable (fun x : ℝ => (if 1 ≤ x then F x else 0) / x ^ 2) :=
      hmeas_F.div (measurable_id.pow_const 2)
    refine hmeas_g.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    simp only [Set.mem_Ici] at hx
    simp [hx]
  have hIci_eq : Set.Ici (1 : ℝ) = ⋃ k : ℕ, Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := by
    ext x
    simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · intro hx
      let k : ℕ := Nat.floor (Real.log x / Real.log 2)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hx0 : 0 < x := by linarith
      refine ⟨k, ?_, ?_⟩
      · have h1 : (k : ℝ) ≤ Real.log x / Real.log 2 :=
          Nat.floor_le (div_nonneg (Real.log_nonneg hx) (le_of_lt hlog2_pos))
        rw [le_div_iff₀ hlog2_pos] at h1
        have h2 : Real.log ((2 : ℝ) ^ k) ≤ Real.log x := by rw [Real.log_pow]; linarith
        exact (Real.log_le_log_iff (by positivity) hx0).mp h2
      · have h1 : Real.log x / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [div_lt_iff₀ hlog2_pos] at h1
        have h2 : Real.log x < Real.log ((2 : ℝ) ^ (k + 1)) := by
          rw [Real.log_pow]; push_cast; linarith
        exact (Real.log_lt_log_iff hx0 (by positivity)).mp h2
    · rintro ⟨k, hlo, _⟩
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hlt
      linarith [hxi.2, hxj.1]
    · have : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hgt
      linarith [hxj.2, hxi.1]
  have hlint_eq : ∫⁻ x in Set.Ici (1 : ℝ), ENNReal.ofReal (F x / x ^ 2) =
      ∑' k : ℕ, ∫⁻ x in Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
        ENNReal.ofReal (F x / x ^ 2) := by
    rw [hIci_eq, MeasureTheory.lintegral_iUnion (fun _ => measurableSet_Ico) hdisj]
  have hpow1 : ∀ k : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ k := fun k => one_le_pow₀ (by norm_num)
  have hnn : ∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ F x / x ^ 2 := fun x hx =>
    div_nonneg (hnonneg x hx) (sq_nonneg x)
  -- Per-shell lower and upper lintegral bounds.
  have hshell_lo : ∀ k : ℕ,
      ENNReal.ofReal ((1 : ℝ) / 4 * (F ((2 : ℝ) ^ k) / (2 : ℝ) ^ k)) ≤
        ∫⁻ x in Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ENNReal.ofReal (F x / x ^ 2) := by
    intro k
    have hconst : ∀ x ∈ Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
        ENNReal.ofReal (F ((2 : ℝ) ^ k) / ((2 : ℝ) ^ (k + 1)) ^ 2) ≤
          ENNReal.ofReal (F x / x ^ 2) := by
      intro x ⟨hlo, hhi⟩
      apply ENNReal.ofReal_le_ofReal
      have hx1 : 1 ≤ x := le_trans (hpow1 k) hlo
      have hF : F ((2 : ℝ) ^ k) ≤ F x := hmono (hpow1 k) hx1 hlo
      have hsq : x ^ 2 ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 :=
        sq_le_sq' (by linarith [hpow1 k]) (le_of_lt hhi)
      calc F ((2 : ℝ) ^ k) / ((2 : ℝ) ^ (k + 1)) ^ 2
          ≤ F x / ((2 : ℝ) ^ (k + 1)) ^ 2 := div_le_div_of_nonneg_right hF (by positivity)
        _ ≤ F x / x ^ 2 := div_le_div_of_nonneg_left (hnonneg x hx1) (by positivity) hsq
    calc ENNReal.ofReal ((1 : ℝ) / 4 * (F ((2 : ℝ) ^ k) / (2 : ℝ) ^ k))
        = ENNReal.ofReal (F ((2 : ℝ) ^ k) / ((2 : ℝ) ^ (k + 1)) ^ 2) *
            volume (Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) := by
          rw [Real.volume_Ico, ← ENNReal.ofReal_mul (div_nonneg (hnonneg _ (hpow1 k)) (by positivity))]
          congr 1
          have hpk : (2 : ℝ) ^ k ≠ 0 := by positivity
          rw [pow_succ]
          field_simp [hpk]
          ring
      _ = ∫⁻ _x in Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
            ENNReal.ofReal (F ((2 : ℝ) ^ k) / ((2 : ℝ) ^ (k + 1)) ^ 2) :=
          (MeasureTheory.setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ENNReal.ofReal (F x / x ^ 2) :=
          MeasureTheory.setLIntegral_mono' measurableSet_Ico hconst
  have hshell_hi : ∀ k : ℕ,
      ∫⁻ x in Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ENNReal.ofReal (F x / x ^ 2) ≤
        ENNReal.ofReal (2 * (F ((2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ (k + 1))) := by
    intro k
    have hconst : ∀ x ∈ Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
        ENNReal.ofReal (F x / x ^ 2) ≤
          ENNReal.ofReal (F ((2 : ℝ) ^ (k + 1)) / ((2 : ℝ) ^ k) ^ 2) := by
      intro x ⟨hlo, hhi⟩
      apply ENNReal.ofReal_le_ofReal
      have hx1 : 1 ≤ x := le_trans (hpow1 k) hlo
      have hF : F x ≤ F ((2 : ℝ) ^ (k + 1)) := hmono hx1 (hpow1 (k + 1)) (le_of_lt hhi)
      have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ x ^ 2 :=
        sq_le_sq' (by linarith [hpow1 k]) hlo
      calc F x / x ^ 2
          ≤ F ((2 : ℝ) ^ (k + 1)) / x ^ 2 := div_le_div_of_nonneg_right hF (by positivity)
        _ ≤ F ((2 : ℝ) ^ (k + 1)) / ((2 : ℝ) ^ k) ^ 2 :=
            div_le_div_of_nonneg_left (hnonneg _ (hpow1 (k + 1))) (by positivity) hsq
    calc ∫⁻ x in Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)), ENNReal.ofReal (F x / x ^ 2)
        ≤ ∫⁻ _x in Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
            ENNReal.ofReal (F ((2 : ℝ) ^ (k + 1)) / ((2 : ℝ) ^ k) ^ 2) :=
          MeasureTheory.setLIntegral_mono' measurableSet_Ico hconst
      _ = ENNReal.ofReal (F ((2 : ℝ) ^ (k + 1)) / ((2 : ℝ) ^ k) ^ 2) *
            volume (Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) :=
          MeasureTheory.setLIntegral_const _ _
      _ = ENNReal.ofReal (2 * (F ((2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ (k + 1))) := by
          rw [Real.volume_Ico, ← ENNReal.ofReal_mul (div_nonneg (hnonneg _ (hpow1 (k + 1))) (by positivity))]
          congr 1
          have hpk : (2 : ℝ) ^ k ≠ 0 := by positivity
          rw [pow_succ]
          field_simp [hpk]
          ring
  have hhasFinite_iff :
      IntegrableOn (fun x : ℝ => F x / x ^ 2) (Set.Ici 1) volume ↔
        ∫⁻ x in Set.Ici (1 : ℝ), ENNReal.ofReal (F x / x ^ 2) < ⊤ := by
    constructor
    · intro hint
      have h := hint.2
      have hcongr : ∫⁻ x in Set.Ici (1 : ℝ), ENNReal.ofReal (F x / x ^ 2) =
          ∫⁻ x in Set.Ici (1 : ℝ), ‖F x / x ^ 2‖ₑ := by
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ici fun x hx => ?_
        rw [Real.enorm_eq_ofReal (hnn x hx)]
      rw [hcongr]
      exact h
    · intro hfin
      refine ⟨haesm, ?_⟩
      change ∫⁻ x in Set.Ici (1 : ℝ), ‖F x / x ^ 2‖ₑ < ⊤
      have hcongr : ∫⁻ x in Set.Ici (1 : ℝ), ‖F x / x ^ 2‖ₑ =
          ∫⁻ x in Set.Ici (1 : ℝ), ENNReal.ofReal (F x / x ^ 2) := by
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ici fun x hx => ?_
        rw [Real.enorm_eq_ofReal (hnn x hx)]
      rw [hcongr]
      exact hfin
  rw [hhasFinite_iff, hlint_eq]
  constructor
  · intro hlt
    have hsum_lo : ∑' k : ℕ, ENNReal.ofReal ((1 : ℝ) / 4 * (F ((2 : ℝ) ^ k) / (2 : ℝ) ^ k)) < ⊤ :=
      lt_of_le_of_lt (ENNReal.tsum_le_tsum hshell_lo) hlt
    have hsum_scaled : Summable (fun k : ℕ => (1 : ℝ) / 4 * (F ((2 : ℝ) ^ k) / (2 : ℝ) ^ k)) := by
      refine summable_of_sum_range_le
        (c := (∑' k : ℕ, ENNReal.ofReal ((1 : ℝ) / 4 * (F ((2 : ℝ) ^ k) / (2 : ℝ) ^ k))).toReal)
        (fun k => mul_nonneg (by norm_num) (div_nonneg (hnonneg _ (hpow1 k)) (by positivity)))
        (fun n => ?_)
      have hfin : (∑' k : ℕ, ENNReal.ofReal ((1 : ℝ) / 4 * (F ((2 : ℝ) ^ k) / (2 : ℝ) ^ k))) ≠ ⊤ :=
        ne_of_lt hsum_lo
      have hle : ∑ k ∈ Finset.range n,
          ENNReal.ofReal ((1 : ℝ) / 4 * (F ((2 : ℝ) ^ k) / (2 : ℝ) ^ k)) ≤
          ∑' k : ℕ, ENNReal.ofReal ((1 : ℝ) / 4 * (F ((2 : ℝ) ^ k) / (2 : ℝ) ^ k)) :=
        ENNReal.sum_le_tsum (Finset.range n)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ =>
        mul_nonneg (by norm_num) (div_nonneg (hnonneg _ (hpow1 k)) (by positivity)))] at hle
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
    have h4 := hsum_scaled.mul_left 4
    simpa [mul_assoc] using h4
  · intro hsum
    have hshift : Summable (fun k : ℕ => 2 * (F ((2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ (k + 1))) :=
      (hsum.comp_injective Nat.succ_injective).mul_left 2
    calc ∑' k : ℕ, ∫⁻ x in Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)),
            ENNReal.ofReal (F x / x ^ 2)
        ≤ ∑' k : ℕ, ENNReal.ofReal (2 * (F ((2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ (k + 1))) :=
          ENNReal.tsum_le_tsum hshell_hi
      _ = ENNReal.ofReal (∑' k : ℕ, 2 * (F ((2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ (k + 1))) := by
          rw [ENNReal.ofReal_tsum_of_nonneg
            (fun k => mul_nonneg (by norm_num) (div_nonneg (hnonneg _ (hpow1 (k + 1))) (by positivity)))
            hshift]
      _ < ⊤ := ENNReal.ofReal_lt_top

/-! ### 6. Main Theorems (JSP-001000 / Erdős Problem #1195) -/

/-- **Main Theorem (JSP-001000 / Erdős Problem #1195):**
    Let `F : ℝ → ℝ` be nondecreasing and nonnegative on `[1, ∞)`. Then there exists a measurable
    set `S ⊆ (0, ∞)` with no nontrivial integer quotients (`x / y ∉ ℤ` for all distinct `x, y ∈ S`)
    satisfying `|S ∩ (0, x)| ≥ F(x)` for all sufficiently large `x`, if and only if
    `∫_1^∞ F(x) / x² dx < ∞`. -/
theorem erdos_1195_iff {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Ici 1))
    (hnonneg : ∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ F x) :
    (∃ S : Set ℝ,
      S ⊆ Set.Ioi 0 ∧
      MeasurableSet S ∧
      NoIntQuotient S ∧
      ∀ᶠ x in atTop, ENNReal.ofReal (F x) ≤ volume (S ∩ Set.Ioo 0 x)) ↔
    IntegrableOn (fun x : ℝ => F x / x ^ 2) (Set.Ici 1) volume := by
  rw [integrableOn_div_sq_iff_summable_dyadic hmono hnonneg]
  have hpow1 : ∀ k : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ k := fun k => one_le_pow₀ (by norm_num)
  constructor
  · -- Forward direction: dyadic shifts yield bounded partial sums `∑ F(2^k) / 2^k`.
    rintro ⟨S, hS_pos, hS_meas, hS_noInt, hev⟩
    rw [Filter.eventually_atTop] at hev
    obtain ⟨X₀, hX₀⟩ := hev
    let N₀ : ℕ := max 1 (Nat.ceil (max X₀ 1))
    have hbound_tail : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, F ((2 : ℝ) ^ (k + N₀)) / (2 : ℝ) ^ (k + N₀) ≤ 2 := by
      intro n
      have hreidx : ∑ k ∈ Finset.range n, F ((2 : ℝ) ^ (k + N₀)) / (2 : ℝ) ^ (k + N₀) =
          ∑ N ∈ Finset.Ico N₀ (N₀ + n), F ((2 : ℝ) ^ N) / (2 : ℝ) ^ N := by
        rw [Finset.sum_Ico_eq_sum_range]
        have hsub : N₀ + n - N₀ = n := by omega
        rw [hsub]
        refine Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm k N₀]
      rw [hreidx]
      calc ∑ N ∈ Finset.Ico N₀ (N₀ + n), F ((2 : ℝ) ^ N) / (2 : ℝ) ^ N
          ≤ ∑ N ∈ Finset.Ico N₀ (N₀ + n),
              (volume (S ∩ Set.Ioo 0 ((2 : ℝ) ^ N))).toReal / (2 : ℝ) ^ N := by
            refine Finset.sum_le_sum fun N hN => ?_
            apply div_le_div_of_nonneg_right _ (by positivity)
            have hN_ge : N₀ ≤ N := (Finset.mem_Ico.mp hN).1
            have hX_le : X₀ ≤ (2 : ℝ) ^ N := by
              have h1 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
              have h2 : (N : ℝ) < (2 : ℝ) ^ N := by
                exact_mod_cast Nat.lt_two_pow_self (n := N)
              have h3 : X₀ ≤ (N₀ : ℝ) := by
                have hc : max X₀ 1 ≤ (Nat.ceil (max X₀ 1) : ℝ) := Nat.le_ceil _
                have hm : (Nat.ceil (max X₀ 1) : ℝ) ≤ (N₀ : ℝ) := by
                  exact_mod_cast le_max_right 1 (Nat.ceil (max X₀ 1))
                linarith [le_max_left X₀ 1]
              linarith
            have hvol := hX₀ ((2 : ℝ) ^ N) hX_le
            have hfin : volume (S ∩ Set.Ioo 0 ((2 : ℝ) ^ N)) ≠ ⊤ :=
              ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
                (measure_mono Set.inter_subset_right)
            have htoR := ENNReal.toReal_mono hfin hvol
            rwa [ENNReal.toReal_ofReal (hnonneg _ (hpow1 N))] at htoR
        _ ≤ ∑ N ∈ Finset.Ico 1 (N₀ + n + 1),
              (volume (S ∩ Set.Ioo 0 ((2 : ℝ) ^ N))).toReal / (2 : ℝ) ^ N := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun N _ _ => by positivity)
            intro N hN
            have h1 := Finset.mem_Ico.mp hN
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        _ ≤ 2 := dyadic_partial_sum_le_two hS_pos hS_meas hS_noInt (N₀ + n)
    have hsum_tail : Summable (fun k : ℕ => F ((2 : ℝ) ^ (k + N₀)) / (2 : ℝ) ^ (k + N₀)) :=
      summable_of_sum_range_le
        (fun k => div_nonneg (hnonneg _ (hpow1 (k + N₀))) (by positivity))
        hbound_tail
    exact (summable_nat_add_iff N₀).mp hsum_tail
  · -- Converse direction: build weights `ρ_j` from the convergent dyadic series & apply Bohr sets.
    intro hsum
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let C : ℝ := 8 / Real.log 2
    have hC_pos : 0 < C := by positivity
    -- Series `g j := C * (F (2^(j+2)) / 2^j)` is summable.
    let g : ℕ → ℝ := fun j => C * (F ((2 : ℝ) ^ (j + 2)) / (2 : ℝ) ^ j)
    have hg_nonneg : ∀ j, 0 ≤ g j := fun j =>
      mul_nonneg (le_of_lt hC_pos) (div_nonneg (hnonneg _ (hpow1 (j + 2))) (by positivity))
    have hg_sum : Summable g := by
      have h1 : Summable (fun j : ℕ => F ((2 : ℝ) ^ (j + 2)) / (2 : ℝ) ^ (j + 2)) :=
        (summable_nat_add_iff 2).mpr hsum
      have h2 := h1.mul_left (4 * C)
      refine h2.congr fun j => ?_
      dsimp only [g]
      have hpow : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by rw [pow_add]; ring
      rw [hpow]
      have hne : (2 : ℝ) ^ j ≠ 0 := by positivity
      field_simp [hne]
    -- Choose `J₀` so that the tail `∑'_{j ≥ J₀} g j ≤ 1 / 24`.
    have htend : Tendsto (fun N : ℕ => ∑' j : ℕ, g (j + N)) atTop (𝓝 0) :=
      tendsto_sum_nat_add g
    have hev_tail : ∀ᶠ N in atTop, ∑' j : ℕ, g (j + N) < 1 / 24 :=
      htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 24))
    obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp hev_tail
    have htail_le : ∑' j : ℕ, g (j + J₀) ≤ 1 / 24 := le_of_lt (hJ₀ J₀ le_rfl)
    -- Define strictly positive weights `ρ j`.
    let eps : ℕ → ℝ := fun j => (1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ j)
    have heps_sum : Summable eps :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have heps_tsum : ∑' j : ℕ, eps j = 1 / 32 := by
      dsimp only [eps]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    let ρ : ℕ → ℝ := fun j => (if J₀ ≤ j then g j else 0) + eps j
    have hρ_pos : ∀ j, 0 < ρ j := by
      intro j
      dsimp only [ρ, eps]
      have h1 : 0 ≤ (if J₀ ≤ j then g j else 0) := by split_ifs <;> [exact hg_nonneg j; exact le_rfl]
      have h2 : (0 : ℝ) < (1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ j) := by positivity
      linarith
    have htrunc_sum : Summable (fun j : ℕ => if J₀ ≤ j then g j else 0) := by
      refine Summable.of_nonneg_of_le (fun j => by split_ifs <;> [exact hg_nonneg j; exact le_rfl])
        (fun j => by split_ifs <;> [exact le_rfl; exact hg_nonneg j]) hg_sum
    have htrunc_tsum : ∑' j : ℕ, (if J₀ ≤ j then g j else 0) = ∑' j : ℕ, g (j + J₀) := by
      rw [← htrunc_sum.sum_add_tsum_nat_add J₀]
      have hinit : ∑ i ∈ Finset.range J₀, (if J₀ ≤ i then g i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hlt : i < J₀ := Finset.mem_range.mp hi
        simp [Nat.not_le_of_lt hlt]
      rw [hinit, zero_add]
      refine tsum_congr fun j => ?_
      simp
    have hρ_sum : Summable ρ := htrunc_sum.add heps_sum
    have hρ_le : ∑' j : ℕ, ρ j ≤ 1 / 12 := by
      dsimp only [ρ]
      rw [htrunc_sum.tsum_add heps_sum, htrunc_tsum, heps_tsum]
      linarith
    obtain ⟨S, hS_pos, hS_meas, hS_noInt, hS_vol⟩ :=
      exists_noIntQuotient_set_of_weights ρ hρ_pos hρ_sum hρ_le
    refine ⟨S, hS_pos, hS_meas, hS_noInt, Filter.eventually_atTop.mpr ⟨(2 : ℝ) ^ (J₀ + 1), ?_⟩⟩
    intro x hx
    have hx1 : 1 ≤ x := le_trans (hpow1 (J₀ + 1)) hx
    have hx0 : 0 < x := by linarith
    -- Pick `k = ⌊log₂ x⌋₊ ≥ J₀ + 1`, so `j := k - 1 ≥ J₀` satisfies `2^(j+1) ≤ x < 2^(j+2)`.
    let k : ℕ := Nat.floor (Real.log x / Real.log 2)
    have hk_ge : J₀ + 1 ≤ k := by
      apply Nat.le_floor
      rw [le_div_iff₀ hlog2_pos]
      have h1 : Real.log ((2 : ℝ) ^ (J₀ + 1)) ≤ Real.log x :=
        Real.log_le_log (by positivity) hx
      rw [Real.log_pow] at h1
      linarith
    let j : ℕ := k - 1
    have hj_ge : J₀ ≤ j := by omega
    have hj1 : j + 1 = k := by omega
    have h2j1_le : (2 : ℝ) ^ (j + 1) ≤ x := by
      rw [hj1]
      have h1 : (k : ℝ) ≤ Real.log x / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg hx1) (le_of_lt hlog2_pos))
      rw [le_div_iff₀ hlog2_pos] at h1
      have h2 : Real.log ((2 : ℝ) ^ k) ≤ Real.log x := by rw [Real.log_pow]; linarith
      exact (Real.log_le_log_iff (by positivity) hx0).mp h2
    have hx_lt : x < (2 : ℝ) ^ (j + 2) := by
      have h1 : Real.log x / Real.log 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hlog2_pos] at h1
      have h2 : Real.log x < Real.log ((2 : ℝ) ^ (j + 2)) := by
        rw [Real.log_pow, show j + 2 = k + 1 by omega]
        push_cast; linarith
      exact (Real.log_lt_log_iff hx0 (by positivity)).mp h2
    have hsub_shell : S ∩ Set.Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)) ⊆ S ∩ Set.Ioo 0 x := by
      intro t ⟨htS, hlo, hhi⟩
      refine ⟨htS, lt_of_lt_of_le (by positivity) hlo, lt_of_lt_of_le hhi h2j1_le⟩
    have hFx_le : F x ≤ (Real.log 2 / 2) * (2 : ℝ) ^ j * ρ j := by
      have hFm : F x ≤ F ((2 : ℝ) ^ (j + 2)) := hmono hx1 (hpow1 (j + 2)) (le_of_lt hx_lt)
      have hρj_ge : g j ≤ ρ j := by
        dsimp only [ρ, eps]
        rw [ite_eq_left_iff.mpr (fun h => (h hj_ge).elim)]
        have : (0 : ℝ) < (1 / 64 : ℝ) * ((1 / 2 : ℝ) ^ j) := by positivity
        linarith
      have hcalc : (Real.log 2 / 2) * (2 : ℝ) ^ j * g j = 4 * F ((2 : ℝ) ^ (j + 2)) := by
        dsimp only [g, C]
        have hpk : (2 : ℝ) ^ j ≠ 0 := by positivity
        field_simp [ne_of_gt hlog2_pos, hpk]
        ring
      have hmul := mul_le_mul_of_nonneg_left hρj_ge (by positivity : 0 ≤ (Real.log 2 / 2) * (2 : ℝ) ^ j)
      have hFn : 0 ≤ F ((2 : ℝ) ^ (j + 2)) := hnonneg _ (hpow1 (j + 2))
      linarith
    calc ENNReal.ofReal (F x)
        ≤ ENNReal.ofReal ((Real.log 2 / 2) * (2 : ℝ) ^ j * ρ j) := ENNReal.ofReal_le_ofReal hFx_le
      _ ≤ volume (S ∩ Set.Ico ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1))) := hS_vol j
      _ ≤ volume (S ∩ Set.Ioo 0 x) := measure_mono hsub_shell

/-- **Corollary with Explicit Infinite Measure (`volume S = ⊤`) & `.toReal` Form (Erdős #1195):**
    When `F : [1, ∞) → [0, ∞)` is nondecreasing with `F(x) → ∞`, the integral condition
    `∫_1^∞ F(x) / x² dx < ∞` holds iff there exists a measurable set `S ⊆ (0, ∞)` of infinite
    Lebesgue measure with no nontrivial integer quotients and `F(x) ≤ (volume (S ∩ (0, x))).toReal`
    for all sufficiently large `x`. -/
theorem erdos_1195_iff_infinite {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Set.Ici 1))
    (hnonneg : ∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ F x)
    (htend : Tendsto F atTop atTop) :
    (∃ S : Set ℝ,
      S ⊆ Set.Ioi 0 ∧
      MeasurableSet S ∧
      volume S = ⊤ ∧
      NoIntQuotient S ∧
      ∀ᶠ x in atTop, F x ≤ (volume (S ∩ Set.Ioo 0 x)).toReal) ↔
    IntegrableOn (fun x : ℝ => F x / x ^ 2) (Set.Ici 1) volume := by
  rw [← erdos_1195_iff hmono hnonneg]
  constructor
  · rintro ⟨S, hS_pos, hS_meas, _, hS_noInt, hev⟩
    refine ⟨S, hS_pos, hS_meas, hS_noInt, ?_⟩
    filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hfin : volume (S ∩ Set.Ioo 0 x) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_right)
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mpr hx
  · rintro ⟨S, hS_pos, hS_meas, hS_noInt, hev⟩
    have hinf : volume S = ⊤ := by
      rw [eq_top_iff]
      by_contra hlt
      have hfin : volume S ≠ ⊤ := fun h => hlt (by rw [h])
      have hM : ∀ᶠ x in atTop, (volume S).toReal + 1 ≤ F x :=
        htend.eventually (Filter.eventually_ge_atTop ((volume S).toReal + 1))
      obtain ⟨x, hx1, hx2⟩ := (hev.and hM).exists
      have hle : ENNReal.ofReal (F x) ≤ volume S :=
        le_trans hx1 (measure_mono Set.inter_subset_left)
      have htoR : F x ≤ (volume S).toReal := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
      linarith
    refine ⟨S, hS_pos, hS_meas, hinf, hS_noInt, ?_⟩
    filter_upwards [hev] with x hx
    have hfin : volume (S ∩ Set.Ioo 0 x) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_right)
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hx

end JSP001000
