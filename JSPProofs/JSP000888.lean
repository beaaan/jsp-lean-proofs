import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum

/-!
# JSP-000888 (Erdős Problem #1069): Szemerédi–Trotter Incidence Theorem & k-Rich Lines

Given a finite set `P ⊂ ℝ²` of `n` points and an integer `k ≥ 2`, a line `ℓ ⊂ ℝ²` is `k`-rich
if `|P ∩ ℓ| ≥ k`. Erdős, Croft, and Purdy asked for the maximum number of `k`-rich lines;
Szemerédi and Trotter (1983, *Extremal problems in discrete geometry*, Combinatorica 3, 381–392)
proved that for any finite `P` of `n` points and `L` of `m` lines,
  `I(P, L) ≤ C ((nm)^{2/3} + n + m)`,
which implies that the number of `k`-rich lines is `O(n² / k³ + n / k)` (and `O(n² / k³)` for
`2 ≤ k ≤ √n`), matching the integer-grid lower bound up to a multiplicative constant.

## Proof architecture (100% self-contained, standard axioms only)

1. **Part 1 — 2D vector geometry, open segments, triangles, and general-position perturbation**:
   Pure real vector algebra on `P2 := ℝ × ℝ` with cross-product orientation `orient`,
   open/closed segments, line-crossing-triangle exit lemmas, and ε-perturbation to general position.
2. **Part 2 — Zero-topology straight-line planar triangulation & exact Euler formula**:
   Every maximal non-crossing straight-line graph on `n ≥ 3` points in general position satisfies
   `T = 2n - h - 2` empty triangles, `|E| = 3n - h - 3 ≤ 3n - 6`, and exact dart-cycle count
   `V - E + F_cycles = 2`, proved purely via `Complex.arg` telescoping angle sums.
3. **Part 3 — Genus-0 rotation systems & polygonal-chain planar Euler inequality**:
   Pure finite permutation invariance `V - E + (cycles + iso) = 2 * numComponents` under edge
   deletion and degree-2 vertex smoothing, yielding `|E| ≤ 3|V| - 6` for arbitrary crossing-free
   polygonal-chain drawings (also exported for `JSP000528`).
4. **Part 4 — Simple-graph & multigraph Crossing Number Inequalities (Székely 1997)**:
   Exact finite Bernoulli subsampling over `Finset` (zero `MeasureTheory`) giving
   `cr ≥ |E|³ / (64 |V|²)` for simple graphs (`|E| ≥ 4|V|`) and `cr ≥ |E|³ / (64 M |V|²)`
   for multigraphs of maximum multiplicity `M` (`|E| ≥ 5 M |V|`).
5. **Part 5 — Szemerédi–Trotter Incidence Theorem & k-Rich Lines Upper Bound (`erdos_1069`)**.
6. **Part 6 — Matching integer-grid lower bound (`rich_lines_lower_bound`)**.
-/

namespace JSP000888

open scoped BigOperators
open Finset

/-! ## Part 1: 2D Vector Geometry, Segments, Triangles, and General Position -/

/-- Points in the Euclidean plane `ℝ²`. -/
abbrev P2 := ℝ × ℝ

/-- 2D vector subtraction. -/
def sub2 (a b : P2) : P2 := (a.1 - b.1, a.2 - b.2)

/-- 2D dot product. -/
def dot2 (u v : P2) : ℝ := u.1 * v.1 + u.2 * v.2

/-- 2D cross product (signed determinant). -/
def cross2 (u v : P2) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Squared Euclidean norm on `ℝ²`. -/
def normSq2 (u : P2) : ℝ := u.1 ^ 2 + u.2 ^ 2

/-- Squared Euclidean distance on `ℝ²`. -/
def distSq2 (a b : P2) : ℝ := normSq2 (sub2 a b)

/-- Signed twice-area orientation of `(a, b, c)`: positive iff `a → b → c` is counter-clockwise. -/
def orient (a b c : P2) : ℝ := cross2 (sub2 b a) (sub2 c a)

/-- Open line segment between `a` and `b`. -/
def openSeg (a b : P2) : Set P2 :=
  {p | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)}

/-- Closed line segment between `a` and `b`. -/
def closedSeg (a b : P2) : Set P2 :=
  {p | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)}

/-- A subset of `ℝ²` is a line if it is an affine 1-dimensional subspace. -/
def IsLine (S : Set P2) : Prop :=
  ∃ p v : P2, v ≠ (0, 0) ∧ S = {q : P2 | ∃ t : ℝ, q = (p.1 + t * v.1, p.2 + t * v.2)}

/-- Open counter-clockwise triangle with vertices `a, b, c` (meaningful when `orient a b c > 0`). -/
def openTri (a b c : P2) : Set P2 :=
  {p | 0 < orient a b p ∧ 0 < orient b c p ∧ 0 < orient c a p}

/-- Closed counter-clockwise triangle with vertices `a, b, c`. -/
def closedTri (a b c : P2) : Set P2 :=
  {p | 0 ≤ orient a b p ∧ 0 ≤ orient b c p ∧ 0 ≤ orient c a p}

/-- Polar angle in `[0, 2π)` of a nonzero vector `v ∈ ℝ²`. -/
noncomputable def polarAngle (v : P2) : ℝ :=
  let θ := Complex.arg (⟨v.1, v.2⟩ : ℂ)
  if 0 ≤ θ then θ else θ + 2 * Real.pi

lemma orient_cycle (a b c : P2) : orient a b c = orient b c a := by
  unfold orient cross2 sub2; ring

lemma orient_cycle2 (a b c : P2) : orient a b c = orient c a b := by
  unfold orient cross2 sub2; ring

lemma orient_swap (a b c : P2) : orient a c b = -orient a b c := by
  unfold orient cross2 sub2; ring

lemma orient_swap12 (a b c : P2) : orient b a c = -orient a b c := by
  unfold orient cross2 sub2; ring

lemma orient_self_left (a b : P2) : orient a a b = 0 := by
  unfold orient cross2 sub2; ring

lemma orient_self_right (a b : P2) : orient a b b = 0 := by
  unfold orient cross2 sub2; ring

lemma orient_self_ends (a b : P2) : orient a b a = 0 := by
  unfold orient cross2 sub2; ring

lemma orient_affine_comb (a b p q : P2) (t : ℝ) :
    orient a b ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) =
      (1 - t) * orient a b p + t * orient a b q := by
  unfold orient cross2 sub2; ring

lemma orient_sum_bary (a b c p : P2) :
    orient a b p + orient b c p + orient c a p = orient a b c := by
  unfold orient cross2 sub2; ring

lemma openSeg_symm (a b : P2) : openSeg a b = openSeg b a := by
  ext p
  constructor <;> rintro ⟨t, ht0, ht1, rfl⟩
  · exact ⟨1 - t, by linarith, by linarith, by ext <;> dsimp <;> ring⟩
  · exact ⟨1 - t, by linarith, by linarith, by ext <;> dsimp <;> ring⟩

lemma closedSeg_symm (a b : P2) : closedSeg a b = closedSeg b a := by
  ext p
  constructor <;> rintro ⟨t, ht0, ht1, rfl⟩
  · exact ⟨1 - t, by linarith, by linarith, by ext <;> dsimp <;> ring⟩
  · exact ⟨1 - t, by linarith, by linarith, by ext <;> dsimp <;> ring⟩

lemma openSeg_subset_closedSeg (a b : P2) : openSeg a b ⊆ closedSeg a b := by
  rintro p ⟨t, ht0, ht1, rfl⟩
  exact ⟨t, le_of_lt ht0, le_of_lt ht1, rfl⟩

lemma left_mem_closedSeg (a b : P2) : a ∈ closedSeg a b :=
  ⟨0, le_refl 0, by norm_num, by ext <;> dsimp <;> ring⟩

lemma right_mem_closedSeg (a b : P2) : b ∈ closedSeg a b :=
  ⟨1, by norm_num, le_refl 1, by ext <;> dsimp <;> ring⟩

lemma orient_eq_zero_of_mem_closedSeg {a b p : P2} (hp : p ∈ closedSeg a b) :
    orient a b p = 0 := by
  rcases hp with ⟨t, _, _, rfl⟩
  rw [orient_affine_comb, orient_self_ends, orient_self_right]; ring

lemma normSq2_nonneg (u : P2) : 0 ≤ normSq2 u := by
  unfold normSq2; positivity

lemma normSq2_eq_zero {u : P2} : normSq2 u = 0 ↔ u = (0, 0) := by
  unfold normSq2
  constructor
  · intro h
    have h1 : u.1 = 0 := by nlinarith
    have h2 : u.2 = 0 := by nlinarith
    exact Prod.ext h1 h2
  · rintro rfl; norm_num

lemma normSq2_pos {u : P2} (hu : u ≠ (0, 0)) : 0 < normSq2 u := by
  rcases eq_or_lt_of_le (normSq2_nonneg u) with h | h
  · exact absurd (normSq2_eq_zero.mp h.symm) hu
  · exact h

lemma distSq2_nonneg (a b : P2) : 0 ≤ distSq2 a b := normSq2_nonneg _

lemma distSq2_eq_zero {a b : P2} : distSq2 a b = 0 ↔ a = b := by
  unfold distSq2
  rw [normSq2_eq_zero]
  unfold sub2
  constructor
  · intro h
    have h1 : a.1 - b.1 = 0 := congrArg Prod.fst h
    have h2 : a.2 - b.2 = 0 := congrArg Prod.snd h
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  · rintro rfl; ext <;> dsimp <;> ring

lemma distSq2_pos {a b : P2} (hab : a ≠ b) : 0 < distSq2 a b := by
  rcases eq_or_lt_of_le (distSq2_nonneg a b) with h | h
  · exact absurd (distSq2_eq_zero.mp h.symm) hab
  · exact h

/-- Lagrange identity in `ℝ²`: `(u · v)² + (u × v)² = ‖u‖² ‖v‖²`. -/
lemma dot2_sq_add_cross2_sq (u v : P2) :
    (dot2 u v) ^ 2 + (cross2 u v) ^ 2 = normSq2 u * normSq2 v := by
  unfold dot2 cross2 normSq2; ring

/-- Cramer's identity in `ℝ²`: `cross(u, v) • w = cross(w, v) • u + cross(u, w) • v`. -/
lemma cramer2 (u v w : P2) :
    cross2 u v * w.1 = cross2 w v * u.1 + cross2 u w * v.1 ∧
    cross2 u v * w.2 = cross2 w v * u.2 + cross2 u w * v.2 := by
  unfold cross2; constructor <;> ring

/-- Two open segments with endpoints in general position (`orient ≠ 0` on all 4 triples)
intersect iff each pair of endpoints lies on strictly opposite sides of the other line. -/
lemma openSeg_inter_iff_orient {a b c d : P2}
    (habc : orient a b c ≠ 0) (_habd : orient a b d ≠ 0)
    (hcda : orient c d a ≠ 0) (_hcdb : orient c d b ≠ 0) :
    (openSeg a b ∩ openSeg c d).Nonempty ↔
      orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0 := by
  constructor
  · rintro ⟨p, ⟨t, ht0, ht1, rfl⟩, ⟨s, hs0, hs1, hp⟩⟩
    have h1 : (1 - s) * orient a b c + s * orient a b d = 0 := by
      have h0 := orient_eq_zero_of_mem_closedSeg
        (openSeg_subset_closedSeg a b ⟨t, ht0, ht1, rfl⟩)
      rw [hp, orient_affine_comb] at h0
      exact h0
    have h2 : (1 - t) * orient c d a + t * orient c d b = 0 := by
      have h0 := orient_eq_zero_of_mem_closedSeg
        (openSeg_subset_closedSeg c d ⟨s, hs0, hs1, rfl⟩)
      rw [← hp, orient_affine_comb] at h0
      exact h0
    constructor
    · have : s * orient a b d = -(1 - s) * orient a b c := by linarith
      have hmul : s * (orient a b c * orient a b d) = -(1 - s) * (orient a b c) ^ 2 := by
        linear_combination orient a b c * this
      have hc2 : 0 < (orient a b c) ^ 2 := sq_pos_of_ne_zero habc
      nlinarith
    · have : t * orient c d b = -(1 - t) * orient c d a := by linarith
      have hmul : t * (orient c d a * orient c d b) = -(1 - t) * (orient c d a) ^ 2 := by
        linear_combination orient c d a * this
      have ha2 : 0 < (orient c d a) ^ 2 := sq_pos_of_ne_zero hcda
      nlinarith
  · rintro ⟨h1, h2⟩
    have hden1 : orient c d a - orient c d b ≠ 0 := by
      intro heq
      have : orient c d a = orient c d b := sub_eq_zero.mp heq
      rw [this] at h2
      have : 0 ≤ (orient c d b) ^ 2 := sq_nonneg _
      nlinarith
    have hden2 : orient a b c - orient a b d ≠ 0 := by
      intro heq
      have : orient a b c = orient a b d := sub_eq_zero.mp heq
      rw [this] at h1
      have : 0 ≤ (orient a b d) ^ 2 := sq_nonneg _
      nlinarith
    set t := orient c d a / (orient c d a - orient c d b)
    set s := orient a b c / (orient a b c - orient a b d)
    have ht0 : 0 < t := by
      dsimp [t]
      rcases lt_or_gt_of_ne hcda with ha | ha
      · have hb : 0 < orient c d b := by nlinarith
        exact div_pos_of_neg_of_neg ha (by linarith)
      · have hb : orient c d b < 0 := by nlinarith
        exact div_pos ha (by linarith)
    have ht1 : t < 1 := by
      dsimp [t]
      rcases lt_or_gt_of_ne hcda with ha | ha
      · have hb : 0 < orient c d b := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]
        linarith
      · have hb : orient c d b < 0 := by nlinarith
        rw [div_lt_one (by linarith)]
        linarith
    have hs0 : 0 < s := by
      dsimp [s]
      rcases lt_or_gt_of_ne habc with hc | hc
      · have hd : 0 < orient a b d := by nlinarith
        exact div_pos_of_neg_of_neg hc (by linarith)
      · have hd : orient a b d < 0 := by nlinarith
        exact div_pos hc (by linarith)
    have hs1 : s < 1 := by
      dsimp [s]
      rcases lt_or_gt_of_ne habc with hc | hc
      · have hd : 0 < orient a b d := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]
        linarith
      · have hd : orient a b d < 0 := by nlinarith
        rw [div_lt_one (by linarith)]
        linarith
    -- Check that the two affine combinations coincide!
    have hD_eq : orient c d a - orient c d b = orient a b d - orient a b c := by
      unfold orient cross2 sub2; ring
    have hp_eq :
        ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) =
        ((1 - s) * c.1 + s * d.1, (1 - s) * c.2 + s * d.2) := by
      dsimp [t, s]
      have hden_ne : orient a b c - orient a b d ≠ 0 := hden2
      have hden1_ne : orient c d a - orient c d b ≠ 0 := hden1
      ext
      · dsimp
        field_simp [hden1_ne, hden_ne]
        unfold orient cross2 sub2; ring
      · dsimp
        field_simp [hden1_ne, hden_ne]
        unfold orient cross2 sub2; ring
    refine ⟨((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2),
      ⟨t, ht0, ht1, rfl⟩, ⟨s, hs0, hs1, hp_eq⟩⟩

/-- Every pair of distinct open segments sharing an endpoint `u` with non-collinear other
endpoints `v, w` (`orient u v w ≠ 0`) is disjoint. -/
lemma openSeg_disjoint_shared {u v w : P2} (h : orient u v w ≠ 0) :
    Disjoint (openSeg u v) (openSeg u w) := by
  rw [Set.disjoint_left]
  rintro p ⟨t, ht0, _, rfl⟩ ⟨s, hs0, _, hp⟩
  have h0 := orient_eq_zero_of_mem_closedSeg
    (openSeg_subset_closedSeg u v ⟨t, ht0, by linarith, rfl⟩)
  rw [hp, orient_affine_comb, orient_self_ends] at h0
  have : s * orient u v w = 0 := by linarith
  rcases mul_eq_zero.mp this with hs | ho
  · linarith
  · exact h ho

/-- A point `p ∈ openSeg a b` cannot be an endpoint `a` or `b` when `a ≠ b`. -/
lemma ne_endpoints_of_mem_openSeg {a b p : P2} (hab : a ≠ b) (hp : p ∈ openSeg a b) :
    p ≠ a ∧ p ≠ b := by
  rcases hp with ⟨t, ht0, ht1, rfl⟩
  constructor
  · intro heq
    have h1 : t * (b.1 - a.1) = 0 := by
      have := congrArg Prod.fst heq; dsimp at this; linarith
    have h2 : t * (b.2 - a.2) = 0 := by
      have := congrArg Prod.snd heq; dsimp at this; linarith
    have hb1 : b.1 = a.1 := by
      rcases mul_eq_zero.mp h1 with ht | hsub
      · linarith
      · linarith
    have hb2 : b.2 = a.2 := by
      rcases mul_eq_zero.mp h2 with ht | hsub
      · linarith
      · linarith
    exact hab (Prod.ext hb1.symm hb2.symm)
  · intro heq
    have h1 : (1 - t) * (a.1 - b.1) = 0 := by
      have := congrArg Prod.fst heq; dsimp at this; linarith
    have h2 : (1 - t) * (a.2 - b.2) = 0 := by
      have := congrArg Prod.snd heq; dsimp at this; linarith
    have ha1 : a.1 = b.1 := by
      rcases mul_eq_zero.mp h1 with ht | hsub
      · linarith
      · linarith
    have ha2 : a.2 = b.2 := by
      rcases mul_eq_zero.mp h2 with ht | hsub
      · linarith
      · linarith
    exact hab (Prod.ext ha1 ha2)

/-- Open segments of two non-collinear segments intersect at most in one point. -/
lemma openSeg_inter_unique {a b c d p q : P2}
    (hnonpar : cross2 (sub2 b a) (sub2 d c) ≠ 0)
    (hp1 : p ∈ openSeg a b) (hp2 : p ∈ openSeg c d)
    (hq1 : q ∈ openSeg a b) (hq2 : q ∈ openSeg c d) : p = q := by
  rcases hp1 with ⟨t1, _, _, rfl⟩
  rcases hp2 with ⟨s1, _, _, hp⟩
  rcases hq1 with ⟨t2, _, _, rfl⟩
  rcases hq2 with ⟨s2, _, _, hq⟩
  have hx : (t1 - t2) * (b.1 - a.1) = (s1 - s2) * (d.1 - c.1) := by
    have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.fst hq
    dsimp at h1 h2; linarith
  have hy : (t1 - t2) * (b.2 - a.2) = (s1 - s2) * (d.2 - c.2) := by
    have h1 := congrArg Prod.snd hp; have h2 := congrArg Prod.snd hq
    dsimp at h1 h2; linarith
  have hdet : (t1 - t2) * cross2 (sub2 b a) (sub2 d c) = 0 := by
    unfold cross2 sub2
    linear_combination (d.2 - c.2) * hx - (d.1 - c.1) * hy
  have ht : t1 = t2 := by
    rcases mul_eq_zero.mp hdet with h | h
    · linarith
    · exact absurd h hnonpar
  rw [ht]

/-- Parameter along a segment from `a` to `b` is unique when `a ≠ b`. -/
lemma seg_param_unique {a b : P2} (hab : a ≠ b) {t1 t2 : ℝ}
    (h : ((1 - t1) * a.1 + t1 * b.1, (1 - t1) * a.2 + t1 * b.2) =
         ((1 - t2) * a.1 + t2 * b.1, (1 - t2) * a.2 + t2 * b.2)) : t1 = t2 := by
  have h1 : (t1 - t2) * (b.1 - a.1) = 0 := by
    have := congrArg Prod.fst h; dsimp at this; linarith
  have h2 : (t1 - t2) * (b.2 - a.2) = 0 := by
    have := congrArg Prod.snd h; dsimp at this; linarith
  by_contra hne
  have hsub : t1 - t2 ≠ 0 := sub_ne_zero.mpr hne
  have hx : b.1 = a.1 := by
    rcases mul_eq_zero.mp h1 with ht | hd
    · exact absurd ht hsub
    · linarith
  have hy : b.2 = a.2 := by
    rcases mul_eq_zero.mp h2 with ht | hd
    · exact absurd ht hsub
    · linarith
  exact hab (Prod.ext hx.symm hy.symm)

/-- Sub-segment transitivity: if `p = (1 - t) a + t b` (`0 < t < 1`), then `openSeg a p ⊆ openSeg a b`. -/
lemma openSeg_prefix_subset {a b : P2} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    openSeg a ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) ⊆ openSeg a b := by
  rintro q ⟨s, hs0, hs1, rfl⟩
  refine ⟨s * t, mul_pos hs0 ht0, by nlinarith, ?_⟩
  ext <;> dsimp <;> ring

/-- Sub-segment suffix: if `p = (1 - t) a + t b` (`0 < t < 1`), then `openSeg p b ⊆ openSeg a b`. -/
lemma openSeg_suffix_subset {a b : P2} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    openSeg ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) b ⊆ openSeg a b := by
  rintro q ⟨s, hs0, hs1, rfl⟩
  refine ⟨t + s * (1 - t), by nlinarith, by nlinarith, ?_⟩
  ext <;> dsimp <;> ring

/-- Triangle exit lemma: if `orient a b c > 0`, `p ∈ openTri a b c` (or `p ∈ openSeg b c`),
and `q ∉ closedTri a b c`, then `openSeg p q` intersects at least one of the three closed
sides `closedSeg a b`, `closedSeg b c`, `closedSeg c a` (or passes through a vertex) at a
point strictly between `p` and `q` — more specifically, for `p ∈ openTri a b c` and
`q ∉ closedTri a b c`, `openSeg p q` meets the boundary of `Δ(a,b,c)`. -/
lemma openSeg_exit_tri {a b c p q : P2}
    (htri : 0 < orient a b c)
    (hp : p ∈ openTri a b c) (hq : q ∉ closedTri a b c) :
    ∃ x ∈ openSeg p q,
      x ∈ closedSeg a b ∨ x ∈ closedSeg b c ∨ x ∈ closedSeg c a := by
  rcases hp with ⟨hp1, hp2, hp3⟩
  have hnot : ¬ (0 ≤ orient a b q ∧ 0 ≤ orient b c q ∧ 0 ≤ orient c a q) := hq
  -- For `t ∈ [0, 1]`, the three signed orientations are affine functions `f_i(t)` with `f_i(0) > 0`
  -- and at least one `f_i(1) < 0`. Take the smallest root `t* ∈ (0, 1)` where some `f_i(t*) = 0`!
  let f1 : ℝ → ℝ := fun t => (1 - t) * orient a b p + t * orient a b q
  let f2 : ℝ → ℝ := fun t => (1 - t) * orient b c p + t * orient b c q
  let f3 : ℝ → ℝ := fun t => (1 - t) * orient c a p + t * orient c a q
  -- Compute candidate root for each side that becomes negative at t = 1 (else 2).
  let r1 : ℝ := if orient a b q < 0 then orient a b p / (orient a b p - orient a b q) else 2
  let r2 : ℝ := if orient b c q < 0 then orient b c p / (orient b c p - orient b c q) else 2
  let r3 : ℝ := if orient c a q < 0 then orient c a p / (orient c a p - orient c a q) else 2
  have hroot' : ∀ (u v : ℝ), 0 < u →
      let r := if v < 0 then u / (u - v) else 2
      0 < r ∧ (v < 0 → r < 1 ∧ (1 - r) * u + r * v = 0) ∧
      (∀ t, 0 ≤ t → t ≤ 1 → t ≤ r → 0 ≤ (1 - t) * u + t * v) := by
    intro u v hu
    dsimp only
    by_cases hv : v < 0
    · simp only [hv, ↓reduceIte]
      have hden : 0 < u - v := by linarith
      refine ⟨div_pos hu hden, fun _ => ⟨(div_lt_one hden).mpr (by linarith), by
        field_simp [ne_of_gt hden]; ring⟩, fun t _ _ ht => ?_⟩
      have hmul : t * (u - v) ≤ u := (le_div_iff₀ hden).mp ht
      linarith
    · simp only [hv, ↓reduceIte]
      have hv' : 0 ≤ v := le_of_not_gt hv
      exact ⟨by norm_num, False.elim, fun t ht0 ht1 _ => by nlinarith⟩
  have hr1 := hroot' (orient a b p) (orient a b q) hp1
  have hr2 := hroot' (orient b c p) (orient b c q) hp2
  have hr3 := hroot' (orient c a p) (orient c a q) hp3
  set t := min r1 (min r2 r3)
  have ht0 : 0 < t := lt_min hr1.1 (lt_min hr2.1 hr3.1)
  have ht1 : t < 1 := by
    by_cases h1 : orient a b q < 0
    · exact lt_of_le_of_lt (min_le_left _ _) (hr1.2.1 h1).1
    · by_cases h2 : orient b c q < 0
      · exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (hr2.2.1 h2).1
      · have h3 : orient c a q < 0 := by
          have h1' : 0 ≤ orient a b q := le_of_not_gt h1
          have h2' : 0 ≤ orient b c q := le_of_not_gt h2
          by_contra h3
          exact hnot ⟨h1', h2', le_of_not_gt h3⟩
        exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (hr3.2.1 h3).1
  have hf1_nn : 0 ≤ f1 t := hr1.2.2 t (le_of_lt ht0) (le_of_lt ht1) (min_le_left _ _)
  have hf2_nn : 0 ≤ f2 t :=
    hr2.2.2 t (le_of_lt ht0) (le_of_lt ht1) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hf3_nn : 0 ≤ f3 t :=
    hr3.2.2 t (le_of_lt ht0) (le_of_lt ht1) (le_trans (min_le_right _ _) (min_le_right _ _))
  set x : P2 := ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)
  have hx1 : orient a b x = f1 t := orient_affine_comb a b p q t
  have hx2 : orient b c x = f2 t := orient_affine_comb b c p q t
  have hx3 : orient c a x = f3 t := orient_affine_comb c a p q t
  -- Helper: if `x ∈ closedTri a b c` and `orient u v x = 0`, then `x ∈ closedSeg u v`!
  have mem_side : ∀ (u v w : P2), 0 < orient u v w →
      orient u v x = 0 → 0 ≤ orient v w x → 0 ≤ orient w u x → x ∈ closedSeg u v := by
    intro u v w hpos h0 hv hw
    have htot : orient v w x + orient w u x = orient u v w := by
      have := orient_sum_bary u v w x; linarith
    refine ⟨orient w u x / orient u v w, div_nonneg hw (le_of_lt hpos),
      (div_le_one hpos).mpr (by linarith), ?_⟩
    have hc := cramer2 (sub2 v u) (sub2 w u) (sub2 x u)
    have hcr1 : cross2 (sub2 v u) (sub2 w u) = orient u v w := rfl
    have hcr2 : cross2 (sub2 v u) (sub2 x u) = 0 := h0
    have hcr3 : cross2 (sub2 x u) (sub2 w u) = orient w u x := by
      unfold orient cross2 sub2; ring
    rw [hcr1, hcr2, hcr3] at hc
    have hne : orient u v w ≠ 0 := ne_of_gt hpos
    ext
    · dsimp [sub2] at hc ⊢
      field_simp [hne]; linarith [hc.1]
    · dsimp [sub2] at hc ⊢
      field_simp [hne]; linarith [hc.2]
  refine ⟨x, ⟨t, ht0, ht1, rfl⟩, ?_⟩
  rcases min_cases r1 (min r2 r3) with ⟨ht_eq, _⟩ | ⟨ht_eq, _⟩
  · have ht_eq' : t = r1 := ht_eq
    have hq1 : orient a b q < 0 := by
      by_contra h
      have : r1 = 2 := by dsimp [r1]; simp only [h, ↓reduceIte]
      linarith
    left
    have hx1_zero : orient a b x = 0 := by
      rw [hx1]; dsimp only [f1]; rw [ht_eq']; exact (hr1.2.1 hq1).2
    exact mem_side a b c htri hx1_zero (by rw [hx2]; exact hf2_nn) (by rw [hx3]; exact hf3_nn)
  · rcases min_cases r2 r3 with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
    · have ht_eq' : t = r2 := ht_eq.trans hm_eq
      have hq2 : orient b c q < 0 := by
        by_contra h
        have : r2 = 2 := by dsimp [r2]; simp only [h, ↓reduceIte]
        linarith
      right; left
      have hx2_zero : orient b c x = 0 := by
        rw [hx2]; dsimp only [f2]; rw [ht_eq']; exact (hr2.2.1 hq2).2
      exact mem_side b c a (by rw [← orient_cycle]; exact htri) hx2_zero
        (by rw [hx3]; exact hf3_nn) (by rw [hx1]; exact hf1_nn)
    · have ht_eq' : t = r3 := ht_eq.trans hm_eq
      have hq3 : orient c a q < 0 := by
        by_contra h
        have : r3 = 2 := by dsimp [r3]; simp only [h, ↓reduceIte]
        linarith
      right; right
      have hx3_zero : orient c a x = 0 := by
        rw [hx3]; dsimp only [f3]; rw [ht_eq']; exact (hr3.2.1 hq3).2
      exact mem_side c a b (by rw [← orient_cycle2]; exact htri) hx3_zero
        (by rw [hx1]; exact hf1_nn) (by rw [hx2]; exact hf2_nn)

/-- A valid straight-line non-crossing drawing of a simple graph on a finite set `V ⊂ ℝ²`. -/
structure StraightPlanar (V : Finset P2) (G : SimpleGraph V) : Prop where
  /-- No vertex lies on the open segment of any edge. -/
  no_vert_on_edge : ∀ u v w : V, G.Adj u v → (w : P2) ∉ openSeg u v
  /-- Distinct edges have disjoint open segments. -/
  disjoint_edges : ∀ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
    s(u₁, v₁) ≠ s(u₂, v₂) → Disjoint (openSeg u₁ v₁) (openSeg u₂ v₂)

/-- General position: no three distinct points of `V` are collinear. -/
def InGeneralPosition (V : Finset P2) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → b ≠ c → a ≠ c → orient a b c ≠ 0

/-- Two disjoint closed segments in `ℝ²` are separated by a strictly positive distance. -/
lemma closedSeg_disjoint_pos_dist {a b c d : P2}
    (h : Disjoint (closedSeg a b) (closedSeg c d)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ closedSeg a b, ∀ q ∈ closedSeg c d, δ ≤ distSq2 p q := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨(0, 0), ⟨le_refl 0, by norm_num⟩, ⟨le_refl 0, by norm_num⟩⟩
  let g : ℝ × ℝ → ℝ := fun ts =>
    distSq2 ((1 - ts.1) * a.1 + ts.1 * b.1, (1 - ts.1) * a.2 + ts.1 * b.2)
            ((1 - ts.2) * c.1 + ts.2 * d.1, (1 - ts.2) * c.2 + ts.2 * d.2)
  have hcont : Continuous g := by
    unfold g distSq2 normSq2 sub2
    fun_prop
  obtain ⟨⟨t0, s0⟩, hmem, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hpos : 0 < g (t0, s0) := by
    have hp : ((1 - t0) * a.1 + t0 * b.1, (1 - t0) * a.2 + t0 * b.2) ∈ closedSeg a b :=
      ⟨t0, hmem.1.1, hmem.1.2, rfl⟩
    have hq : ((1 - s0) * c.1 + s0 * d.1, (1 - s0) * c.2 + s0 * d.2) ∈ closedSeg c d :=
      ⟨s0, hmem.2.1, hmem.2.2, rfl⟩
    have hneq : ((1 - t0) * a.1 + t0 * b.1, (1 - t0) * a.2 + t0 * b.2) ≠
                ((1 - s0) * c.1 + s0 * d.1, (1 - s0) * c.2 + s0 * d.2) := by
      intro heq
      exact Set.disjoint_left.mp h hp (heq ▸ hq)
    exact distSq2_pos hneq
  refine ⟨g (t0, s0), hpos, ?_⟩
  rintro p ⟨t, ht0, ht1, rfl⟩ q ⟨s, hs0, hs1, rfl⟩
  exact hmin (show (t, s) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 from ⟨⟨ht0, ht1⟩, ⟨hs0, hs1⟩⟩)

/-- Every straight-line planar graph on `V` can be perturbed to an isomorphic straight-line planar
graph on a set `V'` of the same cardinality in general position. -/
lemma straightPlanar_to_general_position {V : Finset P2} {G : SimpleGraph V}
    (hG : StraightPlanar V G) :
    ∃ (V' : Finset P2) (e : V ≃ V'),
      InGeneralPosition V' ∧
      StraightPlanar V' (G.map e.toEmbedding) := by
  classical
  -- Move one vertex at a time into general position relative to all other vertices!
  -- Maintain an embedding `pos : V → P2` that is injective, straight-planar for `G`, and
  -- has `k` vertices already placed in general position with respect to all previous ones.
  -- Better: induct on `S : Finset V` (vertices not yet perturbed), requiring every triple
  -- containing at least one vertex outside `S` to be non-collinear!
  have step : ∀ (S : Finset V) (pos : V → P2),
      Function.Injective pos →
      (∀ u v w : V, G.Adj u v → pos w ∉ openSeg (pos u) (pos v)) →
      (∀ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
        Disjoint (openSeg (pos u₁) (pos v₁)) (openSeg (pos u₂) (pos v₂))) →
      (∀ a b c : V, a ≠ b → b ≠ c → a ≠ c → (a ∉ S ∨ b ∉ S ∨ c ∉ S) →
        orient (pos a) (pos b) (pos c) ≠ 0) →
      ∃ pos' : V → P2,
        Function.Injective pos' ∧
        (∀ u v w : V, G.Adj u v → pos' w ∉ openSeg (pos' u) (pos' v)) ∧
        (∀ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
          Disjoint (openSeg (pos' u₁) (pos' v₁)) (openSeg (pos' u₂) (pos' v₂))) ∧
        (∀ a b c : V, a ≠ b → b ≠ c → a ≠ c → orient (pos' a) (pos' b) (pos' c) ≠ 0) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro pos hinj hnv hdisj hgp
      exact ⟨pos, hinj, hnv, hdisj, fun a b c hab hbc hac =>
        hgp a b c hab hbc hac (Or.inl (Finset.notMem_empty a))⟩
    | @insert v₀ S hv₀ ih =>
      intro pos hinj hnv hdisj hgp
      -- Perturb ONLY `pos v₀` by a tiny vector `w` (within radius `ε > 0`) avoiding all lines
      -- determined by pairs in `V \ {v₀}`!
      -- Step A: Find `ε > 0` such that ANY `q` with `distSq2 q (pos v₀) < ε^2` keeps
      -- `pos' = Function.update pos v₀ q` injective and preserves all non-vertex-on-edge &
      -- non-crossing conditions!
      -- Notice: if `q` avoids ALL lines through pairs of `V \ {v₀}`, then ANY triple involving
      -- `v₀` is AUTOMATICALLY non-collinear (`orient ≠ 0`)!
      -- In particular, for two edges sharing an endpoint, `openSeg_disjoint_shared` holds
      -- AUTOMATICALLY whenever `q` avoids those lines!
      -- And for a vertex `w` and an edge `{u, v}`: if `v₀ ∈ {u, v, w}`, then `{u, v, w}` are
      -- non-collinear so `w ∉ openSeg u v` AUTOMATICALLY!
      -- So the ONLY geometric conditions we need `ε > 0` to preserve are:
      -- (1) `q ≠ pos u` for all `u ≠ v₀` (follows automatically from avoiding lines, or `ε < min dist`);
      -- (2) for any two vertex-disjoint edges `{u₁, v₁}` and `{u₂, v₂}` with `v₀ ∈ {u₁, v₁}`,
      --     `Disjoint (closedSeg (pos' u₁) (pos' v₁)) (closedSeg (pos u₂) (pos v₂))`!
      -- Why are `closedSeg (pos u₁) (pos v₁)` and `closedSeg (pos u₂) (pos v₂)` ALREADY disjoint?
      -- Because `{u₁,v₁}` and `{u₂,v₂}` are vertex-disjoint, their open segments are disjoint,
      -- and no vertex lies on the open segment of the other edge, and `pos` is injective!
      have hclosed_disj : ∀ u₁ v₁ u₂ v₂ : V,
          G.Adj u₁ v₁ → G.Adj u₂ v₂ →
          u₁ ≠ u₂ → u₁ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
          Disjoint (closedSeg (pos u₁) (pos v₁)) (closedSeg (pos u₂) (pos v₂)) := by
        intro u₁ v₁ u₂ v₂ ha1 ha2 h1 h2 h3 h4
        rw [Set.disjoint_left]
        intro x hx1 hx2
        rcases hx1 with ⟨t, ht0, ht1, rfl⟩
        rcases hx2 with ⟨s, hs0, hs1, hxeq⟩
        have hne_s : s(u₁, v₁) ≠ s(u₂, v₂) := by
          intro heq
          have : u₁ ∈ s(u₂, v₂) := heq ▸ Sym2.mem_mk_left u₁ v₁
          rw [Sym2.mem_iff] at this
          rcases this with rfl | rfl <;> contradiction
        by_cases ht0' : t = 0
        · subst ht0'
          have hpos_eq : ((1 - (0 : ℝ)) * (pos u₁).1 + 0 * (pos v₁).1,
              (1 - (0 : ℝ)) * (pos u₁).2 + 0 * (pos v₁).2) = pos u₁ := by ext <;> dsimp <;> ring
          rw [hpos_eq] at hxeq
          by_cases hs0' : s = 0
          · subst hs0'
            have : pos u₁ = pos u₂ := by
              rw [hxeq]; ext <;> dsimp <;> ring
            exact h1 (hinj this)
          · by_cases hs1' : s = 1
            · subst hs1'
              have : pos u₁ = pos v₂ := by
                rw [hxeq]; ext <;> dsimp <;> ring
              exact h2 (hinj this)
            · exact hnv u₂ v₂ u₁ ha2 ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'),
                lt_of_le_of_ne hs1 hs1', hxeq⟩
        · by_cases ht1' : t = 1
          · subst ht1'
            have hpos_eq : ((1 - (1 : ℝ)) * (pos u₁).1 + 1 * (pos v₁).1,
                (1 - (1 : ℝ)) * (pos u₁).2 + 1 * (pos v₁).2) = pos v₁ := by ext <;> dsimp <;> ring
            rw [hpos_eq] at hxeq
            by_cases hs0' : s = 0
            · subst hs0'
              have : pos v₁ = pos u₂ := by
                rw [hxeq]; ext <;> dsimp <;> ring
              exact h3 (hinj this)
            · by_cases hs1' : s = 1
              · subst hs1'
                have : pos v₁ = pos v₂ := by
                  rw [hxeq]; ext <;> dsimp <;> ring
                exact h4 (hinj this)
              · exact hnv u₂ v₂ v₁ ha2 ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'),
                  lt_of_le_of_ne hs1 hs1', hxeq⟩
          · by_cases hs0' : s = 0
            · subst hs0'
              have hpos_eq : ((1 - (0 : ℝ)) * (pos u₂).1 + 0 * (pos v₂).1,
                  (1 - (0 : ℝ)) * (pos u₂).2 + 0 * (pos v₂).2) = pos u₂ := by ext <;> dsimp <;> ring
              rw [hpos_eq] at hxeq
              exact hnv u₁ v₁ u₂ ha1 ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'),
                lt_of_le_of_ne ht1 ht1', hxeq.symm⟩
            · by_cases hs1' : s = 1
              · subst hs1'
                have hpos_eq : ((1 - (1 : ℝ)) * (pos u₂).1 + 1 * (pos v₂).1,
                    (1 - (1 : ℝ)) * (pos u₂).2 + 1 * (pos v₂).2) = pos v₂ := by
                  ext <;> dsimp <;> ring
                rw [hpos_eq] at hxeq
                exact hnv u₁ v₁ v₂ ha1 ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'),
                  lt_of_le_of_ne ht1 ht1', hxeq.symm⟩
              · exact Set.disjoint_left.mp (hdisj u₁ v₁ u₂ v₂ ha1 ha2 hne_s)
                  ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', rfl⟩
                  ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs0'), lt_of_le_of_ne hs1 hs1', hxeq⟩
      -- Collect positive lower bounds for all relevant pairs of vertex-disjoint edges & vertices!
      have hsep_edges : ∃ δ : ℝ, 0 < δ ∧
          (∀ u : V, u ≠ v₀ → δ ≤ distSq2 (pos v₀) (pos u)) ∧
          (∀ v₁ u₂ v₂ : V, G.Adj v₀ v₁ → G.Adj u₂ v₂ →
            v₀ ≠ u₂ → v₀ ≠ v₂ → v₁ ≠ u₂ → v₁ ≠ v₂ →
            ∀ p ∈ closedSeg (pos v₀) (pos v₁), ∀ q ∈ closedSeg (pos u₂) (pos v₂),
              δ ≤ distSq2 p q) := by
        -- Build finite list of positive bounds over `Finset.univ`!
        let P_vert : Finset V := Finset.univ.filter (fun u => u ≠ v₀)
        let P_edge : Finset (V × V × V) :=
          (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter (fun t =>
            G.Adj v₀ t.1 ∧ G.Adj t.2.1 t.2.2 ∧
            v₀ ≠ t.2.1 ∧ v₀ ≠ t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2)
        have h_each_edge : ∀ t ∈ P_edge, ∃ δ : ℝ, 0 < δ ∧
            ∀ p ∈ closedSeg (pos v₀) (pos t.1), ∀ q ∈ closedSeg (pos t.2.1) (pos t.2.2),
              δ ≤ distSq2 p q := by
          intro ⟨v₁, u₂, v₂⟩ ht
          simp only [P_edge, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
          exact closedSeg_disjoint_pos_dist
            (hclosed_disj v₀ v₁ u₂ v₂ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2)
        choose δe hδe_pos hδe_le using h_each_edge
        let vals : Finset ℝ :=
          insert 1 (P_vert.image (fun u => distSq2 (pos v₀) (pos u)) ∪
            P_edge.attach.image (fun t => δe t.1 t.2))
        have hvals_ne : vals.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
        refine ⟨vals.min' hvals_ne, ?_, ?_, ?_⟩
        · rw [Finset.lt_min'_iff]
          intro r hr
          simp only [vals, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists] at hr
          rcases hr with rfl | ⟨u, hu, hmem, rfl⟩ | ⟨t, ht, hteq⟩
          · norm_num
          · simp only [P_vert, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact distSq2_pos (fun h => hmem (hinj h.symm))
          · rw [← hteq]; exact hδe_pos t ht
        · intro u hu
          apply Finset.min'_le
          simp only [vals, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
          right; left
          exact ⟨u, by simp [P_vert, hu], rfl⟩
        · intro v₁ u₂ v₂ ha1 ha2 h1 h2 h3 h4 p hp q hq
          have hmem : (v₁, u₂, v₂) ∈ P_edge := by
            simp [P_edge, ha1, ha2, h1, h2, h3, h4]
          calc vals.min' hvals_ne
              ≤ δe (v₁, u₂, v₂) hmem := by
                apply Finset.min'_le
                simp only [vals, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
                  Finset.mem_attach, true_and, Subtype.exists]
                right; right
                exact ⟨(v₁, u₂, v₂), hmem, rfl⟩
            _ ≤ distSq2 p q := hδe_le (v₁, u₂, v₂) hmem p hp q hq
      obtain ⟨δ, hδ_pos, hδ_vert, hδ_edge⟩ := hsep_edges
      -- Pick a perturbation `q` with `distSq2 q (pos v₀) < δ / 4` avoiding all lines through
      -- pairs of distinct vertices in `V \ {v₀}`!
      -- Simply parametrize `q(t) = (pos v₀.1 + r * t, pos v₀.2 + r * t^2)` for `t ∈ (0, 1)`
      -- with small `r > 0`! Every line `ax + by = c` (`(a,b) ≠ (0,0)`) intersects the parabola
      -- in at most 2 values of `t`!
      have hpick_q : ∃ q : P2, distSq2 q (pos v₀) < δ / 4 ∧
          (∀ a b : V, a ≠ v₀ → b ≠ v₀ → a ≠ b → orient (pos a) (pos b) q ≠ 0) := by
        set r := Real.sqrt (δ / 16)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
        have hr_sq : r ^ 2 = δ / 16 := Real.sq_sqrt (by linarith)
        let curve : ℝ → P2 := fun t => ((pos v₀).1 + r * t, (pos v₀).2 + r * t ^ 2)
        -- For each pair `(a, b)` with `a ≠ b`, the set `{t ∈ ℝ | orient (pos a) (pos b) (curve t) = 0}`
        -- has at most 2 elements (it's a nonzero quadratic/linear polynomial in `t`)!
        let pairs : Finset (V × V) :=
          (Finset.univ ×ˢ Finset.univ).filter (fun ab => ab.1 ≠ v₀ ∧ ab.2 ≠ v₀ ∧ ab.1 ≠ ab.2)
        have hfin_bad : ∀ ab ∈ pairs,
            ({t : ℝ | orient (pos ab.1) (pos ab.2) (curve t) = 0}).Finite := by
          intro ⟨a, b⟩ hab
          simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hab
          have hne_pos : pos a ≠ pos b := fun h => hab.2.2 (hinj h)
          set dx := (pos b).1 - (pos a).1
          set dy := (pos b).2 - (pos a).2
          have hd_ne : dx ≠ 0 ∨ dy ≠ 0 := by
            by_contra h; push Not at h
            exact hne_pos (Prod.ext (by linarith) (by linarith))
          let P : Polynomial ℝ :=
            Polynomial.C (orient (pos a) (pos b) (pos v₀)) +
            Polynomial.C (-r * dy) * Polynomial.X +
            Polynomial.C (r * dx) * Polynomial.X ^ 2
          have hP_eval : ∀ t, P.eval t = orient (pos a) (pos b) (curve t) := by
            intro t
            simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, Polynomial.eval_pow, curve, orient, cross2, sub2, dx, dy]
            ring
          have hP_ne : P ≠ 0 := by
            intro hP0
            have hc1 : P.coeff 1 = 0 := by rw [hP0]; simp
            have hc2 : P.coeff 2 = 0 := by rw [hP0]; simp
            simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
              Polynomial.coeff_X_pow, Polynomial.coeff_C] at hc1 hc2
            norm_num at hc1 hc2
            rcases hd_ne with hdx | hdy
            · rcases hc2 with hr0 | hdx0
              · exact ne_of_gt hr_pos hr0
              · exact hdx hdx0
            · rcases hc1 with hr0 | hdy0
              · exact ne_of_gt hr_pos hr0
              · exact hdy hdy0
          have hsub : {t : ℝ | orient (pos a) (pos b) (curve t) = 0} ⊆ (P.roots.toFinset : Set ℝ) := by
            intro t ht
            change orient (pos a) (pos b) (curve t) = 0 at ht
            rw [← hP_eval t] at ht
            simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
              Polynomial.IsRoot.def, ht]
          exact (P.roots.toFinset.finite_toSet).subset hsub
        have hall_fin : (⋃ ab ∈ (pairs : Set (V × V)),
            {t : ℝ | orient (pos ab.1) (pos ab.2) (curve t) = 0}).Finite :=
          pairs.finite_toSet.biUnion hfin_bad
        have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
        obtain ⟨t, ht_mem, ht_good⟩ := (hinf.sdiff hall_fin).nonempty
        refine ⟨curve t, ?_, ?_⟩
        · unfold distSq2 normSq2 sub2 curve
          have ht0 : 0 < t := ht_mem.1
          have ht1 : t < 1 := ht_mem.2
          have ht_sq : t ^ 2 < 1 := by nlinarith
          have ht_4 : t ^ 4 < 1 := by nlinarith
          have hcalc : ((pos v₀).1 + r * t - (pos v₀).1) ^ 2 +
              ((pos v₀).2 + r * t ^ 2 - (pos v₀).2) ^ 2 = r ^ 2 * (t ^ 2 + t ^ 4) := by ring
          rw [hcalc, hr_sq]
          nlinarith
        · intro a b ha hb hab hzero
          apply ht_good
          refine Set.mem_biUnion (x := (a, b)) ?_ hzero
          simp [pairs, ha, hb, hab]
      obtain ⟨q, hq_close, hq_gp⟩ := hpick_q
      let pos' : V → P2 := Function.update pos v₀ q
      have hpos'_self : pos' v₀ = q := Function.update_self v₀ q pos
      have hpos'_ne : ∀ u, u ≠ v₀ → pos' u = pos u := fun u hu => Function.update_of_ne hu q pos
      -- Check injectivity of `pos'`
      have hinj' : Function.Injective pos' := by
        intro u₁ u₂ heq
        by_cases h1 : u₁ = v₀ <;> by_cases h2 : u₂ = v₀
        · rw [h1, h2]
        · rw [h1, hpos'_self, hpos'_ne u₂ h2] at heq
          have hle := hδ_vert u₂ h2
          -- `distSq2 (pos v₀) (pos u₂) = distSq2 (pos v₀) q = distSq2 q (pos v₀) < δ/4 < δ`
          have hsym : distSq2 (pos v₀) q = distSq2 q (pos v₀) := by
            unfold distSq2 normSq2 sub2; ring
          rw [← heq, hsym] at hle; linarith
        · rw [h2, hpos'_self, hpos'_ne u₁ h1] at heq
          have hle := hδ_vert u₁ h1
          have hsym : distSq2 (pos v₀) q = distSq2 q (pos v₀) := by
            unfold distSq2 normSq2 sub2; ring
          rw [heq, hsym] at hle; linarith
        · rw [hpos'_ne u₁ h1, hpos'_ne u₂ h2] at heq
          exact hinj heq
      -- Check general position for triples with at least one element outside `S`!
      have hgp' : ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c → (a ∉ S ∨ b ∉ S ∨ c ∉ S) →
          orient (pos' a) (pos' b) (pos' c) ≠ 0 := by
        intro a b c hab hbc hac hmem
        by_cases ha : a = v₀
        · subst ha
          rw [hpos'_self, hpos'_ne b hab.symm, hpos'_ne c hac.symm, orient_cycle]
          exact hq_gp b c hab.symm hac.symm hbc
        · by_cases hb : b = v₀
          · subst hb
            rw [hpos'_self, hpos'_ne a ha, hpos'_ne c hbc.symm, orient_cycle2]
            exact hq_gp c a hbc.symm ha hac.symm
          · by_cases hc : c = v₀
            · subst hc
              rw [hpos'_self, hpos'_ne a ha, hpos'_ne b hb]
              exact hq_gp a b ha hb hab
            · rw [hpos'_ne a ha, hpos'_ne b hb, hpos'_ne c hc]
              have hmem' : a ∉ insert v₀ S ∨ b ∉ insert v₀ S ∨ c ∉ insert v₀ S := by
                rcases hmem with h | h | h
                · exact Or.inl (by simp [ha, h])
                · exact Or.inr (Or.inl (by simp [hb, h]))
                · exact Or.inr (Or.inr (by simp [hc, h]))
              exact hgp a b c hab hbc hac hmem'
      -- Helper: any point on `closedSeg q (pos v₁)` is at distance `< δ` from `closedSeg (pos v₀) (pos v₁)`!
      have hseg_shift : ∀ (v₁ : V) (p : P2), p ∈ closedSeg q (pos v₁) →
          ∃ p₀ ∈ closedSeg (pos v₀) (pos v₁), distSq2 p p₀ < δ / 4 := by
        intro v₁ p hp
        rcases hp with ⟨t, ht0, ht1, rfl⟩
        refine ⟨((1 - t) * (pos v₀).1 + t * (pos v₁).1, (1 - t) * (pos v₀).2 + t * (pos v₁).2),
          ⟨t, ht0, ht1, rfl⟩, ?_⟩
        have hcalc : distSq2 ((1 - t) * q.1 + t * (pos v₁).1, (1 - t) * q.2 + t * (pos v₁).2)
            ((1 - t) * (pos v₀).1 + t * (pos v₁).1, (1 - t) * (pos v₀).2 + t * (pos v₁).2) =
            (1 - t) ^ 2 * distSq2 q (pos v₀) := by
          unfold distSq2 normSq2 sub2; ring
        rw [hcalc]
        have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith
        have hnn : 0 ≤ distSq2 q (pos v₀) := distSq2_nonneg _ _
        nlinarith
      -- Check `no_vert_on_edge` for `pos'`
      have hnv' : ∀ u v w : V, G.Adj u v → pos' w ∉ openSeg (pos' u) (pos' v) := by
        intro u v w huv hw
        have huv_ne : u ≠ v := huv.ne
        have hwu : w ≠ u := fun h =>
          (ne_endpoints_of_mem_openSeg (fun h' => huv_ne (hinj' h')) hw).1 (congrArg pos' h)
        have hwv : w ≠ v := fun h =>
          (ne_endpoints_of_mem_openSeg (fun h' => huv_ne (hinj' h')) hw).2 (congrArg pos' h)
        by_cases h_any : u = v₀ ∨ v = v₀ ∨ w = v₀
        · have hne0 : orient (pos' u) (pos' v) (pos' w) ≠ 0 := by
            rcases h_any with rfl | rfl | rfl
            · exact hgp' u v w huv_ne hwv.symm hwu.symm (Or.inl hv₀)
            · exact hgp' u v w huv_ne hwv.symm hwu.symm (Or.inr (Or.inl hv₀))
            · exact hgp' u v w huv_ne hwv.symm hwu.symm (Or.inr (Or.inr hv₀))
          exact hne0 (orient_eq_zero_of_mem_closedSeg (openSeg_subset_closedSeg _ _ hw))
        · push Not at h_any
          rw [hpos'_ne u h_any.1, hpos'_ne v h_any.2.1, hpos'_ne w h_any.2.2] at hw
          exact hnv u v w huv hw
      -- Check `disjoint_edges` for `pos'`
      have hdisj' : ∀ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ → G.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
          Disjoint (openSeg (pos' u₁) (pos' v₁)) (openSeg (pos' u₂) (pos' v₂)) := by
        intro u₁ v₁ u₂ v₂ ha1 ha2 hne_s
        -- Check whether the two edges share an endpoint!
        by_cases h1 : u₁ = u₂
        · subst h1
          have hv_ne : v₁ ≠ v₂ := fun h => hne_s (by rw [h])
          by_cases h_any : u₁ = v₀ ∨ v₁ = v₀ ∨ v₂ = v₀
          · apply openSeg_disjoint_shared
            rcases h_any with rfl | rfl | rfl
            · exact hgp' u₁ v₁ v₂ ha1.ne hv_ne ha2.ne (Or.inl hv₀)
            · exact hgp' u₁ v₁ v₂ ha1.ne hv_ne ha2.ne (Or.inr (Or.inl hv₀))
            · exact hgp' u₁ v₁ v₂ ha1.ne hv_ne ha2.ne (Or.inr (Or.inr hv₀))
          · push Not at h_any
            rw [hpos'_ne u₁ h_any.1, hpos'_ne v₁ h_any.2.1, hpos'_ne v₂ h_any.2.2]
            exact hdisj u₁ v₁ u₁ v₂ ha1 ha2 hne_s
        · by_cases h2 : u₁ = v₂
          · subst h2
            rw [openSeg_symm (pos' u₂) (pos' u₁)]
            have hv_ne : v₁ ≠ u₂ := fun h => hne_s (by rw [h, Sym2.eq_swap])
            by_cases h_any : u₁ = v₀ ∨ v₁ = v₀ ∨ u₂ = v₀
            · apply openSeg_disjoint_shared
              rcases h_any with rfl | rfl | rfl
              · exact hgp' u₁ v₁ u₂ ha1.ne hv_ne ha2.ne.symm (Or.inl hv₀)
              · exact hgp' u₁ v₁ u₂ ha1.ne hv_ne ha2.ne.symm (Or.inr (Or.inl hv₀))
              · exact hgp' u₁ v₁ u₂ ha1.ne hv_ne ha2.ne.symm (Or.inr (Or.inr hv₀))
            · push Not at h_any
              rw [hpos'_ne u₁ h_any.1, hpos'_ne v₁ h_any.2.1, hpos'_ne u₂ h_any.2.2,
                openSeg_symm (pos u₁) (pos u₂)]
              exact hdisj u₁ v₁ u₂ u₁ ha1 ha2 hne_s
          · by_cases h3 : v₁ = u₂
            · subst h3
              rw [openSeg_symm (pos' u₁) (pos' v₁)]
              have hv_ne : u₁ ≠ v₂ := fun h => hne_s (by rw [h, Sym2.eq_swap])
              by_cases h_any : v₁ = v₀ ∨ u₁ = v₀ ∨ v₂ = v₀
              · apply openSeg_disjoint_shared
                rcases h_any with rfl | rfl | rfl
                · exact hgp' v₁ u₁ v₂ ha1.ne.symm hv_ne ha2.ne (Or.inl hv₀)
                · exact hgp' v₁ u₁ v₂ ha1.ne.symm hv_ne ha2.ne (Or.inr (Or.inl hv₀))
                · exact hgp' v₁ u₁ v₂ ha1.ne.symm hv_ne ha2.ne (Or.inr (Or.inr hv₀))
              · push Not at h_any
                rw [hpos'_ne v₁ h_any.1, hpos'_ne u₁ h_any.2.1, hpos'_ne v₂ h_any.2.2,
                  openSeg_symm (pos v₁) (pos u₁)]
                exact hdisj u₁ v₁ v₁ v₂ ha1 ha2 hne_s
            · by_cases h4 : v₁ = v₂
              · subst h4
                rw [openSeg_symm (pos' u₁) (pos' v₁), openSeg_symm (pos' u₂) (pos' v₁)]
                by_cases h_any : v₁ = v₀ ∨ u₁ = v₀ ∨ u₂ = v₀
                · apply openSeg_disjoint_shared
                  rcases h_any with rfl | rfl | rfl
                  · exact hgp' v₁ u₁ u₂ ha1.ne.symm h1 ha2.ne.symm (Or.inl hv₀)
                  · exact hgp' v₁ u₁ u₂ ha1.ne.symm h1 ha2.ne.symm (Or.inr (Or.inl hv₀))
                  · exact hgp' v₁ u₁ u₂ ha1.ne.symm h1 ha2.ne.symm (Or.inr (Or.inr hv₀))
                · push Not at h_any
                  rw [hpos'_ne v₁ h_any.1, hpos'_ne u₁ h_any.2.1, hpos'_ne u₂ h_any.2.2,
                    openSeg_symm (pos v₁) (pos u₁), openSeg_symm (pos v₁) (pos u₂)]
                  exact hdisj u₁ v₁ u₂ v₁ ha1 ha2 hne_s
              · -- Vertex-disjoint edges! At most one of the four vertices equals `v₀`.
                have dis_case : ∀ (a b c d : V), G.Adj a b → G.Adj c d →
                    a = v₀ → c ≠ v₀ → d ≠ v₀ → b ≠ c → b ≠ d →
                    Disjoint (openSeg (pos' a) (pos' b)) (openSeg (pos' c) (pos' d)) := by
                  intro a b c d hab hcd ha hc hd hbc hbd
                  subst ha
                  rw [hpos'_self, hpos'_ne b hab.ne.symm, hpos'_ne c hc, hpos'_ne d hd,
                    Set.disjoint_left]
                  intro p hp1 hp2
                  obtain ⟨p₀, hp₀, hclose⟩ := hseg_shift b p (openSeg_subset_closedSeg _ _ hp1)
                  have hfar := hδ_edge b c d hab hcd hc.symm hd.symm hbc hbd p₀ hp₀ p
                    (openSeg_subset_closedSeg _ _ hp2)
                  have hsym : distSq2 p p₀ = distSq2 p₀ p := by unfold distSq2 normSq2 sub2; ring
                  linarith
                by_cases hu1 : u₁ = v₀
                · exact dis_case u₁ v₁ u₂ v₂ ha1 ha2 hu1 (by rw [← hu1]; exact Ne.symm h1)
                    (by rw [← hu1]; exact Ne.symm h2) h3 h4
                · by_cases hv1 : v₁ = v₀
                  · rw [openSeg_symm (pos' u₁) (pos' v₁)]
                    exact dis_case v₁ u₁ u₂ v₂ ha1.symm ha2 hv1 (by rw [← hv1]; exact Ne.symm h3)
                      (by rw [← hv1]; exact Ne.symm h4) h1 h2
                  · by_cases hu2 : u₂ = v₀
                    · exact (dis_case u₂ v₂ u₁ v₁ ha2 ha1 hu2 hu1 hv1 (Ne.symm h2) (Ne.symm h4)).symm
                    · by_cases hv2 : v₂ = v₀
                      · rw [openSeg_symm (pos' u₂) (pos' v₂)]
                        exact (dis_case v₂ u₂ u₁ v₁ ha2.symm ha1 hv2 hu1 hv1 (Ne.symm h1) (Ne.symm h3)).symm
                      · rw [hpos'_ne u₁ hu1, hpos'_ne v₁ hv1, hpos'_ne u₂ hu2, hpos'_ne v₂ hv2]
                        exact hdisj u₁ v₁ u₂ v₂ ha1 ha2 hne_s
      exact ih pos' hinj' hnv' hdisj' hgp'
  obtain ⟨pos', hinj', hnv', hdisj', hgp'⟩ :=
    step Finset.univ Subtype.val Subtype.val_injective hG.no_vert_on_edge hG.disjoint_edges
      (fun a _ _ _ _ _ h => by simp at h)
  let V' : Finset P2 := Finset.univ.image pos'
  let e : V ≃ V' :=
    { toFun := fun v => ⟨pos' v, Finset.mem_image_of_mem pos' (Finset.mem_univ v)⟩
      invFun := fun x => Classical.choose (Finset.mem_image.mp x.2)
      left_inv := fun v => by
        have h := (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem pos' (Finset.mem_univ v)))).2
        exact hinj' h
      right_inv := fun x => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp x.2)).2 }
  refine ⟨V', e, ?_, ?_⟩
  · intro a ha b hb c hc hab hbc hac
    rcases Finset.mem_image.mp ha with ⟨va, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨vb, _, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨vc, _, rfl⟩
    exact hgp' va vb vc (fun h => hab (congrArg pos' h)) (fun h => hbc (congrArg pos' h))
      (fun h => hac (congrArg pos' h))
  · constructor
    · intro u v w huv
      rcases huv with ⟨_, u0, v0, hadj, rfl, rfl⟩
      have hwu : (w : P2) = pos' (e.symm w) := by
        have := e.apply_symm_apply w
        exact (congrArg Subtype.val this).symm
      rw [hwu]
      exact hnv' u0 v0 (e.symm w) hadj
    · intro u₁ v₁ u₂ v₂ ha1 ha2 hne_s
      rcases ha1 with ⟨_, a1, b1, h1, rfl, rfl⟩
      rcases ha2 with ⟨_, a2, b2, h2, rfl, rfl⟩
      have hne0 : s(a1, b1) ≠ s(a2, b2) := by
        intro heq
        apply hne_s
        exact congrArg (Sym2.map e) heq
      exact hdisj' a1 b1 a2 b2 h1 h2 hne0

/-! ## Part 2: Zero-Topology Maximal Straight-Line Triangulation & Exact Euler Formula -/

/-- Embed `P2 = ℝ × ℝ` into `ℂ`. -/
def toC (u : P2) : ℂ := ⟨u.1, u.2⟩

lemma toC_ne_zero {u : P2} (hu : u ≠ (0, 0)) : toC u ≠ 0 := by
  intro h
  apply hu
  exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

lemma toC_normSq (u : P2) : Complex.normSq (toC u) = normSq2 u := by
  simp [toC, Complex.normSq_apply, normSq2, sq]

lemma toC_div_im (u v : P2) : (toC v / toC u).im = cross2 u v / normSq2 u := by
  rw [Complex.div_im, toC_normSq]
  simp only [toC, cross2]
  ring

lemma toC_div_re (u v : P2) : (toC v / toC u).re = dot2 u v / normSq2 u := by
  rw [Complex.div_re, toC_normSq]
  simp only [toC, dot2]
  ring

lemma toC_neg (u : P2) : toC (-u.1, -u.2) = -toC u := by
  apply Complex.ext <;> simp [toC]

lemma sub2_swap (a b : P2) : toC (sub2 a b) = -toC (sub2 b a) := by
  apply Complex.ext <;> simp [toC, sub2]

lemma sub2_ne_zero {a b : P2} (h : a ≠ b) : sub2 a b ≠ (0, 0) := by
  intro heq
  apply h
  exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst heq))
    (sub_eq_zero.mp (congrArg Prod.snd heq))

lemma cross2_ne_zero_left {u v : P2} (h : cross2 u v ≠ 0) : u ≠ (0, 0) := by
  rintro rfl; exact h (by simp [cross2])

lemma cross2_ne_zero_right {u v : P2} (h : cross2 u v ≠ 0) : v ≠ (0, 0) := by
  rintro rfl; exact h (by simp [cross2])

/-- Positive counter-clockwise turn angle in `(0, π)` when `cross2 u v > 0`. -/
noncomputable def ccwAngle (u v : P2) : ℝ := Complex.arg (toC v / toC u)

lemma ccwAngle_pos_lt_pi {u v : P2} (h : 0 < cross2 u v) :
    0 < ccwAngle u v ∧ ccwAngle u v < Real.pi := by
  have hu : u ≠ (0, 0) := cross2_ne_zero_left (ne_of_gt h)
  have him : 0 < (toC v / toC u).im := by
    rw [toC_div_im]
    exact div_pos h (normSq2_pos hu)
  have hz : toC v / toC u ≠ 0 := by
    intro h0; rw [h0] at him; simp at him
  have hsin : 0 < Real.sin (Complex.arg (toC v / toC u)) := by
    rw [Complex.sin_arg]
    exact div_pos him (norm_pos_iff.mpr hz)
  have hnn : 0 ≤ Complex.arg (toC v / toC u) :=
    Complex.arg_nonneg_iff.mpr (le_of_lt him)
  have hle : Complex.arg (toC v / toC u) ≤ Real.pi := Complex.arg_le_pi _
  unfold ccwAngle
  refine ⟨lt_of_le_of_ne hnn ?_, lt_of_le_of_ne hle ?_⟩
  · intro h0; rw [← h0, Real.sin_zero] at hsin; linarith
  · intro hpi; rw [hpi, Real.sin_pi] at hsin; linarith

lemma polarAngle_range (u : P2) : 0 ≤ polarAngle u ∧ polarAngle u < 2 * Real.pi := by
  unfold polarAngle
  have h1 := Complex.neg_pi_lt_arg (toC u)
  have h2 := Complex.arg_le_pi (toC u)
  have hpi : 0 < Real.pi := Real.pi_pos
  change (0 ≤ if 0 ≤ Complex.arg (toC u) then Complex.arg (toC u) else Complex.arg (toC u) + 2 * Real.pi) ∧
    (if 0 ≤ Complex.arg (toC u) then Complex.arg (toC u) else Complex.arg (toC u) + 2 * Real.pi) < 2 * Real.pi
  split_ifs with h
  · exact ⟨h, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

lemma exp_I_polarAngle {u : P2} (hu : u ≠ (0, 0)) :
    Complex.exp (Complex.I * polarAngle u) = toC u / ‖toC u‖ := by
  have hne : toC u ≠ 0 := toC_ne_zero hu
  have hnorm : (‖toC u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)
  have hbasic : Complex.exp (Complex.I * Complex.arg (toC u)) = toC u / ‖toC u‖ := by
    have hmul := Complex.norm_mul_exp_arg_mul_I (toC u)
    rw [mul_comm (Complex.arg (toC u) : ℂ) Complex.I] at hmul
    exact (eq_div_iff hnorm).mpr (by rw [mul_comm, hmul])
  unfold polarAngle
  change Complex.exp (Complex.I * ↑(if 0 ≤ Complex.arg (toC u) then Complex.arg (toC u)
    else Complex.arg (toC u) + 2 * Real.pi)) = toC u / ‖toC u‖
  split_ifs with h
  · exact hbasic
  · push_cast
    rw [mul_add, Complex.exp_add]
    have h2pi : Complex.exp (Complex.I * (2 * Real.pi)) = 1 := by
      rw [mul_comm]; exact Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
    exact hbasic

lemma exp_I_arg_div {u v : P2} (hu : u ≠ (0, 0)) (hv : v ≠ (0, 0)) :
    Complex.exp (Complex.I * ccwAngle u v) =
      Complex.exp (Complex.I * (polarAngle v - polarAngle u)) := by
  have hzu : toC u ≠ 0 := toC_ne_zero hu
  have hzv : toC v ≠ 0 := toC_ne_zero hv
  have hz : toC v / toC u ≠ 0 := div_ne_zero hzv hzu
  have hnorm : (‖toC v / toC u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hlhs : Complex.exp (Complex.I * ccwAngle u v) = (toC v / toC u) / ‖toC v / toC u‖ := by
    unfold ccwAngle
    have hmul := Complex.norm_mul_exp_arg_mul_I (toC v / toC u)
    rw [mul_comm (Complex.arg (toC v / toC u) : ℂ) Complex.I] at hmul
    exact (eq_div_iff hnorm).mpr (by rw [mul_comm, hmul])
  have hrhs : Complex.exp (Complex.I * (polarAngle v - polarAngle u)) =
      (toC v / ‖toC v‖) / (toC u / ‖toC u‖) := by
    rw [mul_sub, Complex.exp_sub, exp_I_polarAngle hv, exp_I_polarAngle hu]
  rw [hlhs, hrhs, norm_div, Complex.ofReal_div]
  have hnu : (‖toC u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzu)
  have hnv : (‖toC v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzv)
  field_simp [hzu, hnu, hnv]

/-- If `exp(I * a) = exp(I * b)` and `|a - b| < 2π`, then `a = b`. -/
lemma eq_of_exp_I_eq {a b : ℝ}
    (hexp : Complex.exp (Complex.I * a) = Complex.exp (Complex.I * b))
    (h1 : -2 * Real.pi < a - b) (h2 : a - b < 2 * Real.pi) : a = b := by
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  rcases hexp with ⟨k, hk⟩
  have hmul : Complex.I * (a : ℂ) = Complex.I * (b : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := hk
  have him : a = b + (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hmul
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.intCast_re, Complex.intCast_im, zero_mul, one_mul, mul_zero,
      add_zero, zero_add, Complex.mul_re, sub_zero, Complex.re_ofNat] at this
    linarith
  have hk_lt : (k : ℝ) < 1 := by
    have hpi := Real.pi_pos
    nlinarith
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by
    have hpi := Real.pi_pos
    nlinarith
  have hk0 : k = 0 := by
    have hk1 : k < 1 := by exact_mod_cast hk_lt
    have hk2 : -1 < k := by exact_mod_cast hk_gt
    omega
  rw [hk0] at him
  simp at him
  exact him

/-- Exact formula relating `ccwAngle u v` and `polarAngle v - polarAngle u` when `cross2 u v > 0`. -/
lemma ccwAngle_eq_polarAngle_sub {u v : P2} (h : 0 < cross2 u v) :
    ccwAngle u v =
      if polarAngle u < polarAngle v then polarAngle v - polarAngle u
      else polarAngle v - polarAngle u + 2 * Real.pi := by
  have hu : u ≠ (0, 0) := cross2_ne_zero_left (ne_of_gt h)
  have hv : v ≠ (0, 0) := cross2_ne_zero_right (ne_of_gt h)
  have hccw := ccwAngle_pos_lt_pi h
  have hpu := polarAngle_range u
  have hpv := polarAngle_range v
  have hexp := exp_I_arg_div hu hv
  split_ifs with hlt
  · rw [← Complex.ofReal_sub] at hexp
    exact eq_of_exp_I_eq hexp (by linarith) (by linarith)
  · have hge : polarAngle v ≤ polarAngle u := le_of_not_gt hlt
    have hexp2 : Complex.exp (Complex.I * ↑(ccwAngle u v)) =
        Complex.exp (Complex.I * ↑(polarAngle v - polarAngle u + 2 * Real.pi)) := by
      push_cast
      rw [hexp, mul_add, Complex.exp_add]
      have h2pi : Complex.exp (Complex.I * (2 * Real.pi)) = 1 := by
        rw [mul_comm]; exact Complex.exp_two_pi_mul_I
      rw [h2pi, mul_one]
    exact eq_of_exp_I_eq hexp2 (by linarith) (by linarith)

/-- Additivity of counter-clockwise angles inside a half-plane. -/
lemma ccwAngle_add {u v w : P2}
    (h1 : 0 < cross2 u v) (h2 : 0 < cross2 v w) (h3 : 0 < cross2 u w) :
    ccwAngle u v + ccwAngle v w = ccwAngle u w := by
  have hu : u ≠ (0, 0) := cross2_ne_zero_left (ne_of_gt h1)
  have hv : v ≠ (0, 0) := cross2_ne_zero_right (ne_of_gt h1)
  have hw : w ≠ (0, 0) := cross2_ne_zero_right (ne_of_gt h2)
  have ha1 := ccwAngle_pos_lt_pi h1
  have ha2 := ccwAngle_pos_lt_pi h2
  have ha3 := ccwAngle_pos_lt_pi h3
  have hexp : Complex.exp (Complex.I * ↑(ccwAngle u v + ccwAngle v w)) =
      Complex.exp (Complex.I * ↑(ccwAngle u w)) := by
    push_cast
    rw [mul_add, Complex.exp_add, exp_I_arg_div hu hv, exp_I_arg_div hv hw, exp_I_arg_div hu hw,
      ← Complex.exp_add]
    congr 1; ring
  exact eq_of_exp_I_eq hexp (by linarith) (by linarith)

/-- Sum of the three interior angles of a counter-clockwise triangle equals `π`. -/
lemma triangle_angle_sum {a b c : P2} (h : 0 < orient a b c) :
    ccwAngle (sub2 b a) (sub2 c a) +
    ccwAngle (sub2 c b) (sub2 a b) +
    ccwAngle (sub2 a c) (sub2 b c) = Real.pi := by
  have h1 : 0 < cross2 (sub2 b a) (sub2 c a) := h
  have h2 : 0 < cross2 (sub2 c b) (sub2 a b) := by
    change 0 < orient b c a; rw [← orient_cycle]; exact h
  have h3 : 0 < cross2 (sub2 a c) (sub2 b c) := by
    change 0 < orient c a b; rw [← orient_cycle2]; exact h
  have ha1 := ccwAngle_pos_lt_pi h1
  have ha2 := ccwAngle_pos_lt_pi h2
  have ha3 := ccwAngle_pos_lt_pi h3
  have hab : sub2 b a ≠ (0, 0) := cross2_ne_zero_left (ne_of_gt h1)
  have hbc : sub2 c b ≠ (0, 0) := cross2_ne_zero_left (ne_of_gt h2)
  have hca : sub2 a c ≠ (0, 0) := cross2_ne_zero_left (ne_of_gt h3)
  have hba : sub2 a b ≠ (0, 0) := cross2_ne_zero_right (ne_of_gt h2)
  have hcb : sub2 b c ≠ (0, 0) := cross2_ne_zero_right (ne_of_gt h3)
  have hac : sub2 c a ≠ (0, 0) := cross2_ne_zero_right (ne_of_gt h1)
  have hprod :
      (toC (sub2 c a) / toC (sub2 b a)) *
      (toC (sub2 a b) / toC (sub2 c b)) *
      (toC (sub2 b c) / toC (sub2 a c)) = -1 := by
    have hz1 : toC (sub2 b a) ≠ 0 := toC_ne_zero hab
    have hz2 : toC (sub2 c b) ≠ 0 := toC_ne_zero hbc
    have hz3 : toC (sub2 a c) ≠ 0 := toC_ne_zero hca
    rw [sub2_swap c a, sub2_swap a b, sub2_swap b c]
    field_simp [hz1, hz2, hz3]
  have hexp_each : ∀ (u v : P2), u ≠ (0, 0) → v ≠ (0, 0) →
      Complex.exp (Complex.I * ccwAngle u v) = (toC v / toC u) / ‖toC v / toC u‖ := by
    intro u v hu hv
    unfold ccwAngle
    have hz : toC v / toC u ≠ 0 := div_ne_zero (toC_ne_zero hv) (toC_ne_zero hu)
    have hnorm : (‖toC v / toC u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hmul := Complex.norm_mul_exp_arg_mul_I (toC v / toC u)
    rw [mul_comm (Complex.arg (toC v / toC u) : ℂ) Complex.I] at hmul
    exact (eq_div_iff hnorm).mpr (by rw [mul_comm, hmul])
  have hnorm_prod :
      ‖toC (sub2 c a) / toC (sub2 b a)‖ *
      ‖toC (sub2 a b) / toC (sub2 c b)‖ *
      ‖toC (sub2 b c) / toC (sub2 a c)‖ = 1 := by
    rw [← norm_mul, ← norm_mul, hprod, norm_neg, norm_one]
  have hexp : Complex.exp (Complex.I * ↑(ccwAngle (sub2 b a) (sub2 c a) +
      ccwAngle (sub2 c b) (sub2 a b) + ccwAngle (sub2 a c) (sub2 b c))) =
      Complex.exp (Complex.I * ↑Real.pi) := by
    push_cast
    rw [mul_add, mul_add, Complex.exp_add, Complex.exp_add,
      hexp_each _ _ hab hac, hexp_each _ _ hbc hba, hexp_each _ _ hca hcb]
    have hpi : Complex.exp (Complex.I * Real.pi) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    rw [hpi]
    have hdiv :
        (toC (sub2 c a) / toC (sub2 b a) / ↑‖toC (sub2 c a) / toC (sub2 b a)‖) *
        (toC (sub2 a b) / toC (sub2 c b) / ↑‖toC (sub2 a b) / toC (sub2 c b)‖) *
        (toC (sub2 b c) / toC (sub2 a c) / ↑‖toC (sub2 b c) / toC (sub2 a c)‖) =
        ((toC (sub2 c a) / toC (sub2 b a)) * (toC (sub2 a b) / toC (sub2 c b)) *
          (toC (sub2 b c) / toC (sub2 a c))) /
        (↑(‖toC (sub2 c a) / toC (sub2 b a)‖ * ‖toC (sub2 a b) / toC (sub2 c b)‖ *
          ‖toC (sub2 b c) / toC (sub2 a c)‖)) := by
      push_cast; ring
    rw [hdiv, hprod, hnorm_prod]
    simp
  exact eq_of_exp_I_eq hexp (by linarith) (by linarith)

/-- Exterior turning angle + interior angle at a convex corner equals `π`. -/
lemma ext_add_int_angle {e₁ e₂ : P2} (h : 0 < cross2 e₁ e₂) :
    ccwAngle e₁ e₂ + ccwAngle e₂ (-e₁.1, -e₁.2) = Real.pi := by
  have he1 : e₁ ≠ (0, 0) := cross2_ne_zero_left (ne_of_gt h)
  have he2 : e₂ ≠ (0, 0) := cross2_ne_zero_right (ne_of_gt h)
  have hneg : 0 < cross2 e₂ (-e₁.1, -e₁.2) := by unfold cross2 at h ⊢; linarith
  have hneg_ne : (-e₁.1, -e₁.2) ≠ (0, 0) := cross2_ne_zero_right (ne_of_gt hneg)
  have ha1 := ccwAngle_pos_lt_pi h
  have ha2 := ccwAngle_pos_lt_pi hneg
  have hexp_each : ∀ (u v : P2), u ≠ (0, 0) → v ≠ (0, 0) →
      Complex.exp (Complex.I * ccwAngle u v) = (toC v / toC u) / ‖toC v / toC u‖ := by
    intro u v hu hv
    unfold ccwAngle
    have hz : toC v / toC u ≠ 0 := div_ne_zero (toC_ne_zero hv) (toC_ne_zero hu)
    have hnorm : (‖toC v / toC u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hmul := Complex.norm_mul_exp_arg_mul_I (toC v / toC u)
    rw [mul_comm (Complex.arg (toC v / toC u) : ℂ) Complex.I] at hmul
    exact (eq_div_iff hnorm).mpr (by rw [mul_comm, hmul])
  have hprod : (toC e₂ / toC e₁) * (toC (-e₁.1, -e₁.2) / toC e₂) = -1 := by
    rw [toC_neg]
    have hz1 := toC_ne_zero he1
    have hz2 := toC_ne_zero he2
    field_simp [hz1, hz2]
  have hnorm_prod : ‖toC e₂ / toC e₁‖ * ‖toC (-e₁.1, -e₁.2) / toC e₂‖ = 1 := by
    rw [← norm_mul, hprod, norm_neg, norm_one]
  have hexp : Complex.exp (Complex.I * ↑(ccwAngle e₁ e₂ + ccwAngle e₂ (-e₁.1, -e₁.2))) =
      Complex.exp (Complex.I * ↑Real.pi) := by
    push_cast
    rw [mul_add, Complex.exp_add, hexp_each _ _ he1 he2, hexp_each _ _ he2 hneg_ne]
    have hpi : Complex.exp (Complex.I * Real.pi) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    rw [hpi]
    have hdiv : (toC e₂ / toC e₁ / ↑‖toC e₂ / toC e₁‖) *
        (toC (-e₁.1, -e₁.2) / toC e₂ / ↑‖toC (-e₁.1, -e₁.2) / toC e₂‖) =
        ((toC e₂ / toC e₁) * (toC (-e₁.1, -e₁.2) / toC e₂)) /
        ↑(‖toC e₂ / toC e₁‖ * ‖toC (-e₁.1, -e₁.2) / toC e₂‖) := by push_cast; ring
    rw [hdiv, hprod, hnorm_prod]; simp
  exact eq_of_exp_I_eq hexp (by linarith) (by linarith)

/-- Strictly increasing polar angle comparison when `cross2 u v > 0` and both lie in the
upper/lower sequence without wrapping past `0`. -/
lemma polarAngle_lt_of_cross_pos {u v : P2} (h : 0 < cross2 u v)
    (hnowrap : ¬ (u.2 < 0 ∧ 0 ≤ v.2)) : polarAngle u < polarAngle v := by
  have hformula := ccwAngle_eq_polarAngle_sub h
  have hpos := (ccwAngle_pos_lt_pi h).1
  by_contra hle
  push Not at hle
  -- Then `polarAngle v ≤ polarAngle u`, so `ccwAngle u v = polarAngle v - polarAngle u + 2π < π`,
  -- which implies `polarAngle u - polarAngle v > π`, forcing `polarAngle u > π` and `polarAngle v < π`!
  have hlt_pi := (ccwAngle_pos_lt_pi h).2
  have hnot_lt : ¬ (polarAngle u < polarAngle v) := not_lt.mpr hle
  simp only [hnot_lt, ↓reduceIte] at hformula
  have hpu := polarAngle_range u
  have hpv := polarAngle_range v
  have hpu_gt_pi : Real.pi < polarAngle u := by linarith
  have hpv_lt_pi : polarAngle v < Real.pi := by linarith
  -- Show `u.2 < 0` from `polarAngle u > π`, and `0 ≤ v.2` from `polarAngle v < π`!
  have hu2 : u.2 < 0 := by
    unfold polarAngle at hpu_gt_pi
    change Real.pi < (if 0 ≤ Complex.arg (toC u) then Complex.arg (toC u)
      else Complex.arg (toC u) + 2 * Real.pi) at hpu_gt_pi
    split_ifs at hpu_gt_pi with harg
    · linarith [Complex.arg_le_pi (toC u)]
    · have hneg : Complex.arg (toC u) < 0 := lt_of_not_ge harg
      exact Complex.arg_neg_iff.mp hneg
  have hv2 : 0 ≤ v.2 := by
    unfold polarAngle at hpv_lt_pi
    change (if 0 ≤ Complex.arg (toC v) then Complex.arg (toC v)
      else Complex.arg (toC v) + 2 * Real.pi) < Real.pi at hpv_lt_pi
    split_ifs at hpv_lt_pi with harg
    · exact Complex.arg_nonneg_iff.mp harg
    · linarith [Complex.neg_pi_lt_arg (toC v)]
  exact hnowrap ⟨hu2, hv2⟩

/-- A maximal straight-line planar graph on `V`: no non-adjacent pair can be added without
creating a crossing. -/
structure MaxStraightPlanar (V : Finset P2) (G : SimpleGraph V) : Prop extends StraightPlanar V G where
  maximal : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
    ∃ a b : V, G.Adj a b ∧ (openSeg u v ∩ openSeg a b).Nonempty

/-- Every straight-line planar graph on a set `V` in general position extends to a maximal one. -/
lemma exists_maxStraightPlanar {V : Finset P2} (hgp : InGeneralPosition V)
    {G : SimpleGraph V} (hG : StraightPlanar V G) :
    ∃ G' : SimpleGraph V, G ≤ G' ∧ MaxStraightPlanar V G' := by
  classical
  -- Induct on `V.card * V.card - G.edgeFinset.card`!
  suffices h : ∀ (k : ℕ) (H : SimpleGraph V), StraightPlanar V H →
      Fintype.card (Sym2 V) - H.edgeFinset.card ≤ k →
      ∃ G' : SimpleGraph V, H ≤ G' ∧ MaxStraightPlanar V G' by
    exact h (Fintype.card (Sym2 V)) G hG (Nat.sub_le _ _)
  intro k
  induction k with
  | zero =>
    intro H hH hcard
    refine ⟨H, le_rfl, ⟨hH, ?_⟩⟩
    intro u v huv hna
    -- `H.edgeFinset.card = Fintype.card (Sym2 V)` is impossible since `s(u, v) ∉ H.edgeFinset`!
    have hlt : H.edgeFinset.card < Fintype.card (Sym2 V) :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (by
        intro huniv
        have : s(u, v) ∈ H.edgeFinset := by rw [huniv]; exact Finset.mem_univ _
        exact hna (SimpleGraph.mem_edgeFinset.mp this)))
    omega
  | succ k ih =>
    intro H hH hcard
    by_cases hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
        ∃ a b : V, H.Adj a b ∧ (openSeg u v ∩ openSeg a b).Nonempty
    · exact ⟨H, le_rfl, ⟨hH, hmax⟩⟩
    · push Not at hmax
      rcases hmax with ⟨u, v, huv, hna, hdisj_uv⟩
      -- Add edge `s(u, v)` to `H`!
      let H' : SimpleGraph V := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hH_le : H ≤ H' := le_sup_left
      have hH'_adj : ∀ a b : V, H'.Adj a b ↔ H.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
        intro a b
        simp only [H', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
          Sym2.eq_iff]
        constructor
        · rintro (h | ⟨h, _⟩)
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
          · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩
      have hSP' : StraightPlanar V H' := by
        constructor
        · intro a b w hab hw
          have hab_ne : a ≠ b := hab.ne
          have hwa : w ≠ a := fun h =>
            (ne_endpoints_of_mem_openSeg (fun h' => hab_ne (Subtype.ext h')) hw).1 (congrArg Subtype.val h)
          have hwb : w ≠ b := fun h =>
            (ne_endpoints_of_mem_openSeg (fun h' => hab_ne (Subtype.ext h')) hw).2 (congrArg Subtype.val h)
          exact hgp a a.2 b b.2 w w.2
            (fun h' => hab_ne (Subtype.ext h'))
            (fun h' => hwb (Subtype.ext h'.symm))
            (fun h' => hwa (Subtype.ext h'.symm))
            (orient_eq_zero_of_mem_closedSeg (openSeg_subset_closedSeg _ _ hw))
        · intro a₁ b₁ a₂ b₂ ha1 ha2 hne_s
          rw [hH'_adj] at ha1 ha2
          rcases ha1 with ha1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases ha2 with ha2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hH.disjoint_edges a₁ b₁ a₂ b₂ ha1 ha2 hne_s
            · rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm]
              exact hdisj_uv a₁ b₁ ha1
            · rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm, openSeg_symm]
              exact hdisj_uv a₁ b₁ ha1
          · rcases ha2 with ha2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Set.disjoint_iff_inter_eq_empty.mpr (hdisj_uv a₂ b₂ ha2)
            · exact absurd rfl hne_s
            · exact absurd (Sym2.eq_swap) hne_s
          · rcases ha2 with ha2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [openSeg_symm]
              exact Set.disjoint_iff_inter_eq_empty.mpr (hdisj_uv a₂ b₂ ha2)
            · exact absurd (Sym2.eq_swap) hne_s
            · exact absurd rfl hne_s
      have hcard_lt : H.edgeFinset.card < H'.edgeFinset.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he => SimpleGraph.mem_edgeFinset.mpr
          (SimpleGraph.edgeSet_mono hH_le (SimpleGraph.mem_edgeFinset.mp he)), ?_⟩
        intro heq
        have hmem : s(u, v) ∈ H'.edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr ((hH'_adj u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        rw [← heq] at hmem
        exact hna (SimpleGraph.mem_edgeFinset.mp hmem)
      obtain ⟨G', hle', hmax'⟩ := ih H' hSP' (by
        have h1 : H.edgeFinset.card + 1 ≤ H'.edgeFinset.card := hcard_lt
        have h2 : H'.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
        have h3 : Fintype.card (Sym2 V) - H'.edgeFinset.card ≤
            Fintype.card (Sym2 V) - H.edgeFinset.card - 1 := by
          omega
        exact le_trans (by convert h3) (Nat.sub_le_sub_right hcard 1))
      exact ⟨G', le_trans hH_le hle', hmax'⟩

/-- Directed convex-hull edge: `u ≠ v` and every other vertex of `V` lies strictly to the left. -/
def IsHullEdge (V : Finset P2) (u v : V) : Prop :=
  u ≠ v ∧ ∀ w : V, w ≠ u → w ≠ v → 0 < orient u v w

lemma hull_edge_adj {V : Finset P2} {G : SimpleGraph V}
    (hG : MaxStraightPlanar V G) {u v : V} (h : IsHullEdge V u v) : G.Adj u v := by
  by_contra hna
  obtain ⟨a, b, hab, p, hp1, hp2⟩ := hG.maximal u v h.1 hna
  rcases hp2 with ⟨s, hs0, hs1, rfl⟩
  have h0 := orient_eq_zero_of_mem_closedSeg (openSeg_subset_closedSeg u v hp1)
  rw [orient_affine_comb] at h0
  have ha : 0 ≤ orient u v a := by
    by_cases hau : a = u
    · subst hau; rw [orient_self_ends]
    · by_cases hav : a = v
      · subst hav; rw [orient_self_right]
      · exact le_of_lt (h.2 a hau hav)
  have hb : 0 ≤ orient u v b := by
    by_cases hbu : b = u
    · subst hbu; rw [orient_self_ends]
    · by_cases hbv : b = v
      · subst hbv; rw [orient_self_right]
      · exact le_of_lt (h.2 b hbu hbv)
  have hboth : orient u v a = 0 ∧ orient u v b = 0 := ⟨by nlinarith, by nlinarith⟩
  -- Both `a` and `b` must be in `{u, v}`, contradicting `¬ G.Adj u v`!
  have ha_uv : a = u ∨ a = v := by
    by_contra hne; push Not at hne; linarith [h.2 a hne.1 hne.2]
  have hb_uv : b = u ∨ b = v := by
    by_contra hne; push Not at hne; linarith [h.2 b hne.1 hne.2]
  rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
  · exact hab.ne rfl
  · exact hna hab
  · exact hna hab.symm
  · exact hab.ne rfl

/-- Core helper: given `u : V`, a point `p₁ ∉ V` (or `p₁ ∈ openSeg u w` with no edges of `G`
crossing `openSeg u p₁`), and an edge `{a, b}` passing through `p₁` with `orient u p₁ b > 0`
(or `b : V` with `openSeg p₁ b` uncrossed by `G`), there exists a neighbor `z` of `u` in `G`
lying in `closedTri u p₁ b \ {u, p₁}` (in particular `z ∈ openTri u p₁ b ∨ z = b`). -/
lemma neighbor_in_wedge_of_uncrossed_sides {V : Finset P2} (hgp : InGeneralPosition V)
    {G : SimpleGraph V} (hG : MaxStraightPlanar V G)
    {u b : V} {p₁ : P2}
    (htri : 0 < orient u p₁ b)
    (hp₁_on_ab : ∀ x y : V, G.Adj x y → p₁ ∈ openSeg x y →
      orient p₁ b x = 0 ∧ orient p₁ b y = 0)
    (hp₁_no_vert_u : ∀ v : V, v ≠ u → orient u p₁ v = 0 → orient p₁ b v < 0)
    (hp₁_no_vert_b : ∀ v : V, v ≠ b → orient p₁ b v = 0 → orient u p₁ v < 0)
    (hside1 : ∀ x y : V, G.Adj x y → Disjoint (openSeg u p₁) (openSeg x y))
    (hside2 : ∀ x y : V, G.Adj x y → ¬(orient p₁ b x = 0 ∧ orient p₁ b y = 0) →
      Disjoint (openSeg p₁ b) (openSeg x y)) :
    ∃ z : V, G.Adj u z ∧ (z = b ∨ (z : P2) ∈ openTri u p₁ b) := by
  classical
  -- Consider `C := {z : V | z = b ∨ (z : P2) ∈ openTri u p₁ b}` (nonempty since `b ∈ C`).
  -- Pick `z* ∈ C` minimizing `ccwAngle (sub2 p₁ u) (sub2 z u)`!
  let C : Finset V := Finset.univ.filter (fun z => z = b ∨ (z : P2) ∈ openTri u p₁ b)
  have hbC : b ∈ C := by simp [C]
  have hC_ne : C.Nonempty := ⟨b, hbC⟩
  -- Every `z ∈ C` has `0 < orient u p₁ z` (hence `0 < ccwAngle (sub2 p₁ u) (sub2 z u)`).
  have hC_orient : ∀ z ∈ C, 0 < orient u p₁ z := by
    intro z hz
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases hz with rfl | hz
    · exact htri
    · exact hz.1
  obtain ⟨z, hzC, hz_min⟩ :=
    Finset.exists_min_image C (fun z => ccwAngle (sub2 p₁ u) (sub2 z u)) hC_ne
  have hzu_ne : z ≠ u := by
    intro h; subst h; linarith [hC_orient z hzC, orient_self_ends z p₁]
  refine ⟨z, ?_, ?_⟩
  · -- Show `G.Adj u z` by contradiction using maximality!
    by_contra hna
    obtain ⟨x, y, hxy, q, hq1, hq2⟩ := hG.maximal u z hzu_ne.symm hna
    -- `q ∈ openSeg u z ∩ openSeg x y`.
    -- First show `q ∈ openTri u p₁ b` (or if `z = b`, `q ∈ openSeg u b`, and one endpoint of `{x,y}`
    -- enters `openTri u p₁ b` with smaller angle than `z`!).
    -- Specifically, let `z'` be the intersection of the ray `u → z` with `closedSeg p₁ b`!
    -- Even better: for ANY `z ∈ C`, `orient u z b ≥ 0` (strictly `> 0` if `z ≠ b`, `= 0` if `z = b`)
    -- and `orient p₁ b z ≥ 0` (`> 0` if `z ∈ openTri`, `= 0` if `z = b`).
    have hq_o1 : 0 < orient u p₁ q := by
      rcases hq1 with ⟨t, ht0, _, rfl⟩
      rw [orient_affine_comb, orient_self_ends]
      nlinarith [hC_orient z hzC]
    have hq_o2 : 0 < orient p₁ b q := by
      rcases hq1 with ⟨t, ht0, ht1, rfl⟩
      rw [orient_affine_comb]
      have hu_o : 0 < orient p₁ b u := by rw [← orient_cycle]; exact htri
      have hz_o : 0 ≤ orient p₁ b z := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hzC
        rcases hzC with rfl | hz
        · rw [orient_self_right]
        · exact le_of_lt hz.2.1
      nlinarith
    -- Check `orient u z x` vs `orient u z y`: since `q ∈ openSeg u z ∩ openSeg x y`,
    -- `x` and `y` cannot both have `orient u z · ≥ 0` (Wait: `u, z, x` are distinct unless
    -- `x ∈ {u, z}`, impossible since `q ∈ openSeg u z ∩ openSeg x y` and `hgp`!).
    have hx_ne_u : x ≠ u := by
      intro h; subst h
      exact Set.disjoint_left.mp (openSeg_disjoint_shared
        (hgp x x.2 z z.2 y y.2 (Subtype.coe_ne_coe.mpr hzu_ne.symm)
          (fun hy => hna (Subtype.ext hy.symm ▸ hxy))
          (Subtype.coe_ne_coe.mpr hxy.ne))) hq1 hq2
    have hy_ne_u : y ≠ u := by
      intro h; subst h
      rw [openSeg_symm] at hq2
      exact Set.disjoint_left.mp (openSeg_disjoint_shared
        (hgp y y.2 z z.2 x x.2 (Subtype.coe_ne_coe.mpr hzu_ne.symm)
          (fun hx => hna (Subtype.ext hx.symm ▸ hxy.symm))
          (Subtype.coe_ne_coe.mpr hxy.ne.symm))) hq1 hq2
    have hx_ne_z : x ≠ z := by
      intro h; subst h
      rw [openSeg_symm u x] at hq1
      exact Set.disjoint_left.mp (openSeg_disjoint_shared
        (hgp x x.2 u u.2 y y.2 (Subtype.coe_ne_coe.mpr hzu_ne)
          (fun hy => hna (Subtype.ext hy ▸ hxy.symm))
          (Subtype.coe_ne_coe.mpr hxy.ne))) hq1 hq2
    have hy_ne_z : y ≠ z := by
      intro h; subst h
      rw [openSeg_symm u y] at hq1
      rw [openSeg_symm x y] at hq2
      exact Set.disjoint_left.mp (openSeg_disjoint_shared
        (hgp y y.2 u u.2 x x.2 (Subtype.coe_ne_coe.mpr hzu_ne)
          (fun hx => hna (Subtype.ext hx ▸ hxy))
          (Subtype.coe_ne_coe.mpr hxy.ne.symm))) hq1 hq2
    have hox_ne : orient u z x ≠ 0 := hgp u u.2 z z.2 x x.2
      (fun h => hzu_ne (Subtype.ext h.symm)) (fun h => hx_ne_z (Subtype.ext h.symm))
      (fun h => hx_ne_u (Subtype.ext h.symm))
    have hoy_ne : orient u z y ≠ 0 := hgp u u.2 z z.2 y y.2
      (fun h => hzu_ne (Subtype.ext h.symm)) (fun h => hy_ne_z (Subtype.ext h.symm))
      (fun h => hy_ne_u (Subtype.ext h.symm))
    have hprod_neg : orient u z x * orient u z y < 0 := by
      rcases hq2 with ⟨s, hs0, hs1, hq_eq⟩
      have h0 := orient_eq_zero_of_mem_closedSeg (openSeg_subset_closedSeg u z hq1)
      rw [hq_eq, orient_affine_comb] at h0
      have : s * orient u z y = -(1 - s) * orient u z x := by linarith
      have hmul : s * (orient u z x * orient u z y) = -(1 - s) * (orient u z x) ^ 2 := by
        linear_combination orient u z x * this
      have hx2 : 0 < (orient u z x) ^ 2 := sq_pos_of_ne_zero hox_ne
      nlinarith
    -- Pick the endpoint `w ∈ {x, y}` on the STRICT RIGHT of `u → z` (`orient u z w < 0`,
    -- i.e. heading INTO the sub-triangle `Δ(u, p₁, z')` between `u p₁` and `u z`!!).
    -- WLOG `orient u z w < 0` with `q ∈ openSeg u z ∩ openSeg x y` and `openSeg q w ⊆ openSeg x y`.
    have hex_w : ∃ w : V, orient u z w < 0 ∧ openSeg q w ⊆ openSeg x y ∧
        (w = x ∨ w = y) := by
      rcases hq2 with ⟨s, hs0, hs1, rfl⟩
      rcases lt_or_gt_of_ne hox_ne with hxlt | hxgt
      · refine ⟨x, hxlt, ?_, Or.inl rfl⟩
        rw [openSeg_symm]
        exact openSeg_prefix_subset hs0 hs1
      · refine ⟨y, by nlinarith, openSeg_suffix_subset hs0 hs1, Or.inr rfl⟩
    obtain ⟨w, hw_neg, hqw_sub, hw_xy⟩ := hex_w
    -- Now extend the ray `u → z` to intersect `closedSeg p₁ b` at `z'`!
    -- Wait: define `z'` explicitly: `z' = p₁ + α (b - p₁)` where `orient u z z' = 0`!
    -- Specifically, `orient u p₁ z > 0` and `orient u z b ≥ 0`, so
    -- `denom = orient u p₁ z + orient u z b > 0`, and `z' = (orient u z b / denom) p₁ + (orient u p₁ z / denom) b`!
    have hzb_nn : 0 ≤ orient u z b := by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hzC
      rcases hzC with rfl | hz
      · rw [orient_self_right]
      · have := hz.2.2; rw [orient_cycle] at this; exact le_of_lt this
    have hden_pos : 0 < orient u p₁ z + orient u z b := by linarith [hC_orient z hzC]
    set α := orient u p₁ z / (orient u p₁ z + orient u z b)
    have hα0 : 0 < α := div_pos (hC_orient z hzC) hden_pos
    have hα1 : α ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    set z' : P2 := ((1 - α) * p₁.1 + α * b.1.1, (1 - α) * p₁.2 + α * b.1.2)
    have hz'_o1 : 0 < orient u p₁ z' := by
      rw [orient_affine_comb, orient_self_right]
      nlinarith
    have hz'_uz : orient u z z' = 0 := by
      rw [orient_affine_comb]
      dsimp [α]
      have hne : orient u p₁ z + orient u z b ≠ 0 := ne_of_gt hden_pos
      have hswap : orient u z p₁ = -orient u p₁ z := orient_swap u p₁ z
      rw [hswap]
      field_simp [hne]; ring
    -- Show `q ∈ openSeg u z'` (so `q` lies strictly on side `u z'` of `Δ(u, p₁, z')`)!
    -- Even better: for `ε > 0` tiny, `q_ε = (1 - ε) q + ε w ∈ openTri u p₁ z'`!!
    have hq_p1z' : 0 < orient p₁ z' q := by
      have : orient p₁ z' q = α * orient p₁ b q := by
        dsimp [z']
        unfold orient cross2 sub2; ring
      rw [this]; exact mul_pos hα0 hq_o2
    -- Show `w ∈ closedTri u p₁ z'`! If `w ∉ closedTri u p₁ z'`, then for tiny `ε ∈ (0, 1)`,
    -- `q_ε = (1-ε) q + ε w ∈ openTri u p₁ z'`, so `openSeg q_ε w ⊆ openSeg q w ⊆ openSeg x y`
    -- exits `Δ(u, p₁, z')` through one of its 3 closed sides!
    have hw_in : (w : P2) ∈ closedTri u p₁ z' := by
      by_contra hw_out
      -- Choose `ε ∈ (0, 1)` small enough that `orient u p₁ q_ε > 0` and `orient p₁ z' q_ε > 0`
      -- (and `orient z' u q_ε = -orient u z' q_ε = ε * (-orient u z' w) > 0`!!).
      have hqw_uz' : 0 < orient z' u w := by
        -- Since `orient u z z' = 0` and `orient u p₁ z > 0`, `z' - u = λ (z - u)` with `λ > 0`!
        have hlam : orient u p₁ z' / orient u p₁ z > 0 :=
          div_pos hz'_o1 (hC_orient z hzC)
        have hrel : orient z' u w = -(orient u p₁ z' / orient u p₁ z) * orient u z w := by
          set lam := orient u p₁ z' / orient u p₁ z
          have hcr := cramer2 (sub2 p₁ u) (sub2 z u) (sub2 z' u)
          have h1 : cross2 (sub2 p₁ u) (sub2 z u) = orient u p₁ z := rfl
          have h2 : cross2 (sub2 z' u) (sub2 z u) = 0 := by
            have := hz'_uz; unfold orient cross2 sub2 at this; unfold cross2 sub2; linarith
          have h3 : cross2 (sub2 p₁ u) (sub2 z' u) = orient u p₁ z' := rfl
          rw [h1, h2, h3] at hcr
          have hne : orient u p₁ z ≠ 0 := ne_of_gt (hC_orient z hzC)
          have hz'1 : (z'.1 - u.1.1) = lam * (z.1.1 - u.1.1) := by
            dsimp [sub2] at hcr
            dsimp [lam]; field_simp [hne]; linarith [hcr.1]
          have hz'2 : (z'.2 - u.1.2) = lam * (z.1.2 - u.1.2) := by
            dsimp [sub2] at hcr
            dsimp [lam]; field_simp [hne]; linarith [hcr.2]
          unfold orient cross2 sub2
          linear_combination (w.1.2 - u.1.2) * (-hz'1) + (w.1.1 - u.1.1) * hz'2
        rw [hrel]
        nlinarith
      have hq_z'u : orient z' u q = 0 := by
        rcases hq1 with ⟨t, _, _, rfl⟩
        rw [orient_affine_comb, orient_self_right]
        have : orient z' u z = 0 := by
          have := hz'_uz; unfold orient cross2 sub2 at this ⊢; linarith
        rw [this]; ring
      -- Pick `ε > 0` small enough!
      let e1 : ℝ := if orient u p₁ w < 0 then orient u p₁ q / (2 * (orient u p₁ q - orient u p₁ w)) else 1 / 2
      let e2 : ℝ := if orient p₁ z' w < 0 then orient p₁ z' q / (2 * (orient p₁ z' q - orient p₁ z' w)) else 1 / 2
      set ε := min (1 / 2) (min e1 e2)
      have he1_pos : 0 < e1 := by
        dsimp [e1]; split_ifs with h
        · exact div_pos hq_o1 (by linarith)
        · norm_num
      have he2_pos : 0 < e2 := by
        dsimp [e2]; split_ifs with h
        · exact div_pos hq_p1z' (by linarith)
        · norm_num
      have hε0 : 0 < ε := lt_min (by norm_num) (lt_min he1_pos he2_pos)
      have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      set qε : P2 := ((1 - ε) * q.1 + ε * w.1.1, (1 - ε) * q.2 + ε * w.1.2)
      have hqε_tri : qε ∈ openTri u p₁ z' := by
        refine ⟨?_, ?_, ?_⟩
        · rw [orient_affine_comb]
          have hle1 : ε ≤ e1 := le_trans (min_le_right _ _) (min_le_left _ _)
          dsimp [e1] at hle1; split_ifs at hle1 with h
          · have hden : 0 < 2 * (orient u p₁ q - orient u p₁ w) := by linarith
            have := (le_div_iff₀ hden).mp hle1
            nlinarith
          · push Not at h; nlinarith
        · rw [orient_affine_comb]
          have hle2 : ε ≤ e2 := le_trans (min_le_right _ _) (min_le_right _ _)
          dsimp [e2] at hle2; split_ifs at hle2 with h
          · have hden : 0 < 2 * (orient p₁ z' q - orient p₁ z' w) := by linarith
            have := (le_div_iff₀ hden).mp hle2
            nlinarith
          · push Not at h; nlinarith
        · rw [orient_affine_comb, hq_z'u]; nlinarith
      obtain ⟨r, hr_seg, hr_side⟩ := openSeg_exit_tri hz'_o1 hqε_tri hw_out
      have hr_xy : r ∈ openSeg x y := hqw_sub (openSeg_suffix_subset hε0 hε1 hr_seg)
      -- Now `r ∈ openSeg x y` cannot lie on any of the 3 closed sides of `Δ(u, p₁, z')`!
      rcases hr_side with hr1 | hr2 | hr3
      · -- `r ∈ closedSeg u p₁`: either `r = u`, `r = p₁`, or `r ∈ openSeg u p₁`!
        rcases hr1 with ⟨t, ht0, ht1, rfl⟩
        by_cases ht0' : t = 0
        · subst ht0'
          have hreq : ((1 - (0 : ℝ)) * u.1.1 + 0 * p₁.1, (1 - (0 : ℝ)) * u.1.2 + 0 * p₁.2) = (u : P2) := by
            ext <;> dsimp <;> ring
          rw [hreq] at hr_xy
          exact hG.no_vert_on_edge x y u hxy hr_xy
        · by_cases ht1' : t = 1
          · subst ht1'
            have hreq : ((1 - (1 : ℝ)) * u.1.1 + 1 * p₁.1, (1 - (1 : ℝ)) * u.1.2 + 1 * p₁.2) = p₁ := by
              ext <;> dsimp <;> ring
            rw [hreq] at hr_xy
            have ⟨hox0, hoy0⟩ := hp₁_on_ab x y hxy hr_xy
            rcases hq2 with ⟨s, _, _, hqeq⟩
            rw [hqeq, orient_affine_comb, hox0, hoy0] at hq_o2
            linarith
          · exact Set.disjoint_left.mp (hside1 x y hxy)
              ⟨t, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1', rfl⟩ hr_xy
      · -- `r ∈ closedSeg p₁ z' ⊆ closedSeg p₁ b`:
        rcases hr2 with ⟨t, ht0, ht1, rfl⟩
        have hsub_pb : ((1 - t) * p₁.1 + t * z'.1, (1 - t) * p₁.2 + t * z'.2) =
            ((1 - t * α) * p₁.1 + (t * α) * b.1.1, (1 - t * α) * p₁.2 + (t * α) * b.1.2) := by
          dsimp [z']; ext <;> dsimp <;> ring
        rw [hsub_pb] at hr_xy
        by_cases ht0' : t = 0
        · subst ht0'
          have hreq : ((1 - 0 * α) * p₁.1 + 0 * α * b.1.1,
              (1 - 0 * α) * p₁.2 + 0 * α * b.1.2) = p₁ := by
            ext <;> dsimp <;> ring
          rw [hreq] at hr_xy
          have ⟨hox0, hoy0⟩ := hp₁_on_ab x y hxy hr_xy
          rcases hq2 with ⟨s, _, _, hqeq⟩
          rw [hqeq, orient_affine_comb, hox0, hoy0] at hq_o2
          linarith
        · by_cases hta1 : t * α = 1
          · have hreq : ((1 - t * α) * p₁.1 + t * α * b.1.1,
                (1 - t * α) * p₁.2 + t * α * b.1.2) = (b : P2) := by
              rw [hta1]; ext <;> dsimp <;> ring
            rw [hreq] at hr_xy
            exact hG.no_vert_on_edge x y b hxy hr_xy
          · have hnot_col : ¬(orient p₁ b x = 0 ∧ orient p₁ b y = 0) := by
              rintro ⟨hox0, hoy0⟩
              rcases hq2 with ⟨s, _, _, hqeq⟩
              rw [hqeq, orient_affine_comb, hox0, hoy0] at hq_o2
              linarith
            exact Set.disjoint_left.mp (hside2 x y hxy hnot_col)
              ⟨t * α, mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht0')) hα0,
                lt_of_le_of_ne (by nlinarith) hta1, rfl⟩ hr_xy
      · -- `r ∈ closedSeg z' u`: impossible because `qε` and `w` BOTH have `orient z' u · > 0`,
        -- so every point `r ∈ openSeg qε w` has `orient z' u r > 0`, whereas `orient z' u r = 0` on `closedSeg z' u`!
        have hr_zero : orient z' u r = 0 := orient_eq_zero_of_mem_closedSeg hr3
        rcases hr_seg with ⟨s, hs0, hs1, rfl⟩
        rw [orient_affine_comb] at hr_zero
        have h1 : 0 < orient z' u qε := hqε_tri.2.2
        nlinarith
    -- Now `w ∈ closedTri u p₁ z'`! Check that `w ∈ C` (so `w ∈ openTri u p₁ b ∨ w = b`) and
    -- `ccwAngle (sub2 p₁ u) (sub2 w u) < ccwAngle (sub2 p₁ u) (sub2 z u)`, contradicting minimality of `z`!
    have hw_ne_u : w ≠ u := by rcases hw_xy with rfl | rfl; exact hx_ne_u; exact hy_ne_u
    have hw_ne_z : w ≠ z := by rcases hw_xy with rfl | rfl; exact hx_ne_z; exact hy_ne_z
    have hw_o1 : 0 < orient u p₁ w := by
      rcases eq_or_lt_of_le hw_in.1 with h0 | hlt
      · exfalso
        have hlt_neg := hp₁_no_vert_u w hw_ne_u h0.symm
        have hrel : orient p₁ z' w = α * orient p₁ b w := by
          dsimp [z']; unfold orient cross2 sub2; ring
        have hnn : 0 ≤ orient p₁ z' w := hw_in.2.1
        rw [hrel] at hnn
        nlinarith
      · exact hlt
    have hw_C : w ∈ C := by
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      right
      refine ⟨hw_o1, ?_, ?_⟩
      · have hrel : orient p₁ z' w = α * orient p₁ b w := by
          dsimp [z']; unfold orient cross2 sub2; ring
        have hnn : 0 ≤ orient p₁ b w := by
          have := hw_in.2.1; rw [hrel] at this; nlinarith
        rcases eq_or_lt_of_le hnn with h0 | hlt
        · exfalso
          by_cases hwb : w = b
          · subst hwb; linarith
          · have := hp₁_no_vert_b w hwb h0.symm
            linarith
        · exact hlt
      · -- `orient b u w > 0`: since `orient u z w < 0` and `orient u z b ≥ 0` and `orient u p₁ w > 0`,
        -- `w` lies strictly inside the wedge between `u p₁` and `u z`, hence strictly before `u b`!
        have hid : orient u p₁ z * orient u w b =
            orient u p₁ w * orient u z b + orient u p₁ b * (-orient u z w) := by
          unfold orient cross2 sub2; ring
        have hpos : 0 < orient u w b := by nlinarith [hC_orient z hzC]
        rw [orient_cycle]; exact hpos
    have hlt_ang : ccwAngle (sub2 p₁ u) (sub2 w u) < ccwAngle (sub2 p₁ u) (sub2 z u) := by
      have h1 : 0 < cross2 (sub2 p₁ u) (sub2 w u) := hw_o1
      have h2 : 0 < cross2 (sub2 w u) (sub2 z u) := by
        change 0 < orient u w z; rw [orient_swap]; linarith
      have h3 : 0 < cross2 (sub2 p₁ u) (sub2 z u) := hC_orient z hzC
      have hadd := ccwAngle_add h1 h2 h3
      linarith [(ccwAngle_pos_lt_pi h2).1]
    linarith [hz_min w hw_C]
  · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hzC
    exact hzC

/-! ### Reflection across the x-axis (for clockwise mirror of `neighbor_in_wedge_of_uncrossed_sides`) -/

def reflectY (p : P2) : P2 := (p.1, -p.2)

lemma reflectY_invol (p : P2) : reflectY (reflectY p) = p := by
  ext <;> simp [reflectY]

lemma reflectY_injective : Function.Injective reflectY :=
  Function.LeftInverse.injective reflectY_invol

lemma orient_reflectY (a b c : P2) :
    orient (reflectY a) (reflectY b) (reflectY c) = -orient a b c := by
  unfold orient cross2 sub2 reflectY; ring

lemma mem_openSeg_reflectY {a b p : P2} :
    reflectY p ∈ openSeg (reflectY a) (reflectY b) ↔ p ∈ openSeg a b := by
  constructor
  · rintro ⟨t, ht0, ht1, heq⟩
    refine ⟨t, ht0, ht1, ?_⟩
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp [reflectY] at h1 h2
    ext <;> dsimp <;> linarith
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨t, ht0, ht1, ?_⟩
    ext
    · simp [reflectY]
    · dsimp [reflectY]; ring

lemma mem_openTri_reflectY {a b c p : P2} :
    reflectY p ∈ openTri (reflectY a) (reflectY c) (reflectY b) ↔ p ∈ openTri a b c := by
  have h1 : orient (reflectY a) (reflectY c) (reflectY p) = orient c a p := by
    unfold orient cross2 sub2 reflectY; ring
  have h2 : orient (reflectY c) (reflectY b) (reflectY p) = orient b c p := by
    unfold orient cross2 sub2 reflectY; ring
  have h3 : orient (reflectY b) (reflectY a) (reflectY p) = orient a b p := by
    unfold orient cross2 sub2 reflectY; ring
  change (0 < orient (reflectY a) (reflectY c) (reflectY p) ∧
    0 < orient (reflectY c) (reflectY b) (reflectY p) ∧
    0 < orient (reflectY b) (reflectY a) (reflectY p)) ↔
    (0 < orient a b p ∧ 0 < orient b c p ∧ 0 < orient c a p)
  rw [h1, h2, h3]
  tauto

/-- Clockwise mirror of `neighbor_in_wedge_of_uncrossed_sides`: when `orient u p₁ b < 0`
(so `Δ(u, b, p₁)` is CCW) and neither `openSeg u p₁` nor `openSeg p₁ b` is crossed,
there is a neighbor `z` of `u` with `z = b ∨ z ∈ openTri u b p₁`. -/
lemma neighbor_in_wedge_cw {V : Finset P2} (hgp : InGeneralPosition V)
    {G : SimpleGraph V} (hG : MaxStraightPlanar V G)
    {u b : V} {p₁ : P2}
    (htri : orient u p₁ b < 0)
    (hp₁_on_ab : ∀ x y : V, G.Adj x y → p₁ ∈ openSeg x y →
      orient p₁ b x = 0 ∧ orient p₁ b y = 0)
    (hp₁_no_vert_u : ∀ v : V, v ≠ u → orient u p₁ v = 0 → 0 < orient p₁ b v)
    (hp₁_no_vert_b : ∀ v : V, v ≠ b → orient p₁ b v = 0 → 0 < orient u p₁ v)
    (hside1 : ∀ x y : V, G.Adj x y → Disjoint (openSeg u p₁) (openSeg x y))
    (hside2 : ∀ x y : V, G.Adj x y → ¬(orient p₁ b x = 0 ∧ orient p₁ b y = 0) →
      Disjoint (openSeg p₁ b) (openSeg x y)) :
    ∃ z : V, G.Adj u z ∧ (z = b ∨ (z : P2) ∈ openTri u b p₁) := by
  classical
  let V' : Finset P2 := V.image reflectY
  let eV : V ≃ V' :=
    { toFun := fun x => ⟨reflectY x.1, Finset.mem_image_of_mem reflectY x.2⟩
      invFun := fun y => ⟨reflectY y.1, by
        rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxy⟩
        rw [← hxy, reflectY_invol]; exact hx⟩
      left_inv := fun x => Subtype.ext (reflectY_invol x.1)
      right_inv := fun y => Subtype.ext (reflectY_invol y.1) }
  let G' : SimpleGraph V' := G.map eV.toEmbedding
  have hG'_adj : ∀ x y : V', G'.Adj x y ↔ G.Adj (eV.symm x) (eV.symm y) := by
    intro x y
    constructor
    · rintro ⟨_, a, b, hab, rfl, rfl⟩
      simpa using hab
    · intro h
      refine ⟨?_, eV.symm x, eV.symm y, h, eV.apply_symm_apply x, eV.apply_symm_apply y⟩
      intro heq
      exact h.ne (congrArg eV.symm heq)
  have hgp' : InGeneralPosition V' := by
    intro a ha b hb c hc hab hbc hac
    rcases Finset.mem_image.mp ha with ⟨a0, ha0, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b0, hb0, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨c0, hc0, rfl⟩
    rw [orient_reflectY]
    exact neg_ne_zero.mpr (hgp a0 ha0 b0 hb0 c0 hc0
      (fun h => hab (congrArg reflectY h))
      (fun h => hbc (congrArg reflectY h))
      (fun h => hac (congrArg reflectY h)))
  have hG' : MaxStraightPlanar V' G' := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x y w hxy hw
      rw [hG'_adj] at hxy
      have hw' : (eV.symm w : P2) ∈ openSeg (eV.symm x) (eV.symm y) := by
        rw [← mem_openSeg_reflectY]
        have hx : reflectY (eV.symm x : P2) = (x : P2) := congrArg Subtype.val (eV.apply_symm_apply x)
        have hy : reflectY (eV.symm y : P2) = (y : P2) := congrArg Subtype.val (eV.apply_symm_apply y)
        have hww : reflectY (eV.symm w : P2) = (w : P2) := congrArg Subtype.val (eV.apply_symm_apply w)
        rwa [hx, hy, hww]
      exact hG.no_vert_on_edge _ _ _ hxy hw'
    · intro x₁ y₁ x₂ y₂ h1 h2 hne
      rw [hG'_adj] at h1 h2
      have hne' : s(eV.symm x₁, eV.symm y₁) ≠ s(eV.symm x₂, eV.symm y₂) := by
        intro heq; apply hne
        rw [Sym2.eq_iff] at heq ⊢
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨eV.symm.injective h1, eV.symm.injective h2⟩
        · exact Or.inr ⟨eV.symm.injective h1, eV.symm.injective h2⟩
      rw [Set.disjoint_left]
      intro q hq1 hq2
      have hq1' : reflectY q ∈ openSeg (eV.symm x₁) (eV.symm y₁) := by
        rw [← mem_openSeg_reflectY, reflectY_invol]
        have hx : reflectY (eV.symm x₁ : P2) = (x₁ : P2) := congrArg Subtype.val (eV.apply_symm_apply x₁)
        have hy : reflectY (eV.symm y₁ : P2) = (y₁ : P2) := congrArg Subtype.val (eV.apply_symm_apply y₁)
        rwa [hx, hy]
      have hq2' : reflectY q ∈ openSeg (eV.symm x₂) (eV.symm y₂) := by
        rw [← mem_openSeg_reflectY, reflectY_invol]
        have hx : reflectY (eV.symm x₂ : P2) = (x₂ : P2) := congrArg Subtype.val (eV.apply_symm_apply x₂)
        have hy : reflectY (eV.symm y₂ : P2) = (y₂ : P2) := congrArg Subtype.val (eV.apply_symm_apply y₂)
        rwa [hx, hy]
      exact Set.disjoint_left.mp (hG.disjoint_edges _ _ _ _ h1 h2 hne') hq1' hq2'
    · intro x y hne hna
      have hna' : ¬ G.Adj (eV.symm x) (eV.symm y) := fun h => hna ((hG'_adj x y).mpr h)
      obtain ⟨a, c, hac, q, hq1, hq2⟩ := hG.maximal _ _ (fun h => hne (eV.symm.injective h)) hna'
      refine ⟨eV a, eV c, (hG'_adj _ _).mpr (by simpa using hac), reflectY q, ?_, ?_⟩
      · have hx : (x : P2) = reflectY (eV.symm x : P2) := (congrArg Subtype.val (eV.apply_symm_apply x)).symm
        have hy : (y : P2) = reflectY (eV.symm y : P2) := (congrArg Subtype.val (eV.apply_symm_apply y)).symm
        rw [hx, hy, mem_openSeg_reflectY]; exact hq1
      · exact mem_openSeg_reflectY.mpr hq2
  obtain ⟨z', hz'_adj, hz'_pos⟩ := neighbor_in_wedge_of_uncrossed_sides hgp' hG'
    (u := eV u) (b := eV b) (p₁ := reflectY p₁)
    (by change 0 < orient (reflectY u) (reflectY p₁) (reflectY b); rw [orient_reflectY]; linarith)
    (by
      intro x y hxy hp
      rw [hG'_adj] at hxy
      have hp' : p₁ ∈ openSeg (eV.symm x) (eV.symm y) := by
        rw [← mem_openSeg_reflectY]
        have hx : reflectY (eV.symm x : P2) = (x : P2) := congrArg Subtype.val (eV.apply_symm_apply x)
        have hy : reflectY (eV.symm y : P2) = (y : P2) := congrArg Subtype.val (eV.apply_symm_apply y)
        rwa [hx, hy]
      have ⟨h1, h2⟩ := hp₁_on_ab _ _ hxy hp'
      have hx : (x : P2) = reflectY (eV.symm x : P2) := (congrArg Subtype.val (eV.apply_symm_apply x)).symm
      have hy : (y : P2) = reflectY (eV.symm y : P2) := (congrArg Subtype.val (eV.apply_symm_apply y)).symm
      constructor
      · change orient (reflectY p₁) (reflectY b) (x : P2) = 0
        rw [hx, orient_reflectY, h1, neg_zero]
      · change orient (reflectY p₁) (reflectY b) (y : P2) = 0
        rw [hy, orient_reflectY, h2, neg_zero])
    (by
      intro v hvu hor
      have hv : (v : P2) = reflectY (eV.symm v : P2) := (congrArg Subtype.val (eV.apply_symm_apply v)).symm
      have hor' : orient u p₁ (eV.symm v) = 0 := by
        change orient (reflectY u) (reflectY p₁) (v : P2) = 0 at hor
        rw [hv, orient_reflectY] at hor; linarith
      have hlt := hp₁_no_vert_u (eV.symm v) (fun h => hvu (by rw [← h, eV.apply_symm_apply])) hor'
      change orient (reflectY p₁) (reflectY b) (v : P2) < 0
      rw [hv, orient_reflectY]; linarith)
    (by
      intro v hvb hor
      have hv : (v : P2) = reflectY (eV.symm v : P2) := (congrArg Subtype.val (eV.apply_symm_apply v)).symm
      have hor' : orient p₁ b (eV.symm v) = 0 := by
        change orient (reflectY p₁) (reflectY b) (v : P2) = 0 at hor
        rw [hv, orient_reflectY] at hor; linarith
      have hlt := hp₁_no_vert_b (eV.symm v) (fun h => hvb (by rw [← h, eV.apply_symm_apply])) hor'
      change orient (reflectY u) (reflectY p₁) (v : P2) < 0
      rw [hv, orient_reflectY]; linarith)
    (by
      intro x y hxy
      rw [hG'_adj] at hxy
      rw [Set.disjoint_left]
      intro q hq1 hq2
      have hq1' : reflectY q ∈ openSeg u p₁ := by
        rw [← mem_openSeg_reflectY, reflectY_invol]; exact hq1
      have hq2' : reflectY q ∈ openSeg (eV.symm x) (eV.symm y) := by
        rw [← mem_openSeg_reflectY, reflectY_invol]
        have hx : reflectY (eV.symm x : P2) = (x : P2) := congrArg Subtype.val (eV.apply_symm_apply x)
        have hy : reflectY (eV.symm y : P2) = (y : P2) := congrArg Subtype.val (eV.apply_symm_apply y)
        rwa [hx, hy]
      exact Set.disjoint_left.mp (hside1 _ _ hxy) hq1' hq2')
    (by
      intro x y hxy hnc
      rw [hG'_adj] at hxy
      have hx : (x : P2) = reflectY (eV.symm x : P2) := (congrArg Subtype.val (eV.apply_symm_apply x)).symm
      have hy : (y : P2) = reflectY (eV.symm y : P2) := (congrArg Subtype.val (eV.apply_symm_apply y)).symm
      have hnc' : ¬(orient p₁ b (eV.symm x) = 0 ∧ orient p₁ b (eV.symm y) = 0) := by
        rintro ⟨h1, h2⟩; apply hnc
        constructor
        · change orient (reflectY p₁) (reflectY b) (x : P2) = 0
          rw [hx, orient_reflectY, h1, neg_zero]
        · change orient (reflectY p₁) (reflectY b) (y : P2) = 0
          rw [hy, orient_reflectY, h2, neg_zero]
      rw [Set.disjoint_left]
      intro q hq1 hq2
      have hq1' : reflectY q ∈ openSeg p₁ b := by
        rw [← mem_openSeg_reflectY, reflectY_invol]; exact hq1
      have hq2' : reflectY q ∈ openSeg (eV.symm x) (eV.symm y) := by
        rw [← mem_openSeg_reflectY, reflectY_invol, ← hx, ← hy]; exact hq2
      exact Set.disjoint_left.mp (hside2 _ _ hxy hnc') hq1' hq2')
  refine ⟨eV.symm z', ?_, ?_⟩
  · rw [hG'_adj] at hz'_adj; simpa using hz'_adj
  · rcases hz'_pos with hEq | hTri
    · left; rw [hEq, eV.symm_apply_apply]
    · right
      rw [← mem_openTri_reflectY]
      have hz'eq : reflectY (eV.symm z' : P2) = (z' : P2) :=
        congrArg Subtype.val (eV.apply_symm_apply z')
      rw [hz'eq]
      exact hTri

/-- Given a non-edge `(u, w₀)` in a maximal straight-line planar graph in general position,
there is a crossing edge `(a, b)` with `orient u w₀ a < 0 < orient u w₀ b` whose intersection
`p₁` with `openSeg u w₀` is strictly closest to `u` (no edge of `G` crosses `openSeg u p₁`). -/
lemma closest_crossing_on_seg {V : Finset P2} (hgp : InGeneralPosition V)
    {G : SimpleGraph V} (hG : MaxStraightPlanar V G)
    {u w₀ : V} (huw : u ≠ w₀) (hna : ¬ G.Adj u w₀) :
    ∃ (a b : V) (t₁ s : ℝ),
      G.Adj a b ∧ 0 < t₁ ∧ t₁ < 1 ∧ 0 < s ∧ s < 1 ∧
      ((1 - t₁) * u.1.1 + t₁ * w₀.1.1, (1 - t₁) * u.1.2 + t₁ * w₀.1.2) =
        ((1 - s) * a.1.1 + s * b.1.1, (1 - s) * a.1.2 + s * b.1.2) ∧
      orient u w₀ a < 0 ∧ 0 < orient u w₀ b ∧
      ∀ x y : V, G.Adj x y →
        Disjoint (openSeg u ((1 - t₁) * u.1.1 + t₁ * w₀.1.1, (1 - t₁) * u.1.2 + t₁ * w₀.1.2))
          (openSeg x y) := by
  classical
  -- For any edge `(a, b)` crossing `openSeg u w₀`, the unique parameter `t ∈ (0, 1)` along `u → w₀`
  -- equals `orient a b u / (orient a b u - orient a b w₀)`.
  have ht_formula : ∀ (a b : V) (t : ℝ), G.Adj a b →
      0 < t → t < 1 →
      ((1 - t) * u.1.1 + t * w₀.1.1, (1 - t) * u.1.2 + t * w₀.1.2) ∈ openSeg a b →
      orient a b u - orient a b w₀ ≠ 0 ∧
      t = orient a b u / (orient a b u - orient a b w₀) ∧
      orient u w₀ a * orient u w₀ b < 0 := by
    intro a b t hab ht0 ht1 hmem
    have ha_ne_u : a ≠ u := by
      intro h; subst h
      exact Set.disjoint_left.mp (openSeg_disjoint_shared
        (hgp a a.2 w₀ w₀.2 b b.2 (Subtype.coe_ne_coe.mpr huw)
          (fun hb => hna (Subtype.ext hb.symm ▸ hab))
          (Subtype.coe_ne_coe.mpr hab.ne))) ⟨t, ht0, ht1, rfl⟩ hmem
    have hb_ne_u : b ≠ u := by
      intro h; subst h
      rw [openSeg_symm] at hmem
      exact Set.disjoint_left.mp (openSeg_disjoint_shared
        (hgp b b.2 w₀ w₀.2 a a.2 (Subtype.coe_ne_coe.mpr huw)
          (fun ha => hna (Subtype.ext ha.symm ▸ hab.symm))
          (Subtype.coe_ne_coe.mpr hab.ne.symm))) ⟨t, ht0, ht1, rfl⟩ hmem
    have ha_ne_w : a ≠ w₀ := by
      intro h; subst h
      have hp : ((1 - (1 - t)) * a.1.1 + (1 - t) * u.1.1,
          (1 - (1 - t)) * a.1.2 + (1 - t) * u.1.2) ∈ openSeg a u :=
        ⟨1 - t, by linarith, by linarith, rfl⟩
      have heq : ((1 - (1 - t)) * a.1.1 + (1 - t) * u.1.1,
          (1 - (1 - t)) * a.1.2 + (1 - t) * u.1.2) =
          ((1 - t) * u.1.1 + t * a.1.1, (1 - t) * u.1.2 + t * a.1.2) := by
        ext <;> dsimp <;> ring
      rw [← heq] at hmem
      exact Set.disjoint_left.mp (openSeg_disjoint_shared
        (hgp a a.2 u u.2 b b.2 (Subtype.coe_ne_coe.mpr huw.symm)
          (fun hb => hna (Subtype.ext hb ▸ hab.symm))
          (Subtype.coe_ne_coe.mpr hab.ne))) hp hmem
    have hb_ne_w : b ≠ w₀ := by
      intro h; subst h
      have hp : ((1 - (1 - t)) * b.1.1 + (1 - t) * u.1.1,
          (1 - (1 - t)) * b.1.2 + (1 - t) * u.1.2) ∈ openSeg b u :=
        ⟨1 - t, by linarith, by linarith, rfl⟩
      have heq : ((1 - (1 - t)) * b.1.1 + (1 - t) * u.1.1,
          (1 - (1 - t)) * b.1.2 + (1 - t) * u.1.2) =
          ((1 - t) * u.1.1 + t * b.1.1, (1 - t) * u.1.2 + t * b.1.2) := by
        ext <;> dsimp <;> ring
      rw [← heq, openSeg_symm a b] at hmem
      exact Set.disjoint_left.mp (openSeg_disjoint_shared
        (hgp b b.2 u u.2 a a.2 (Subtype.coe_ne_coe.mpr huw.symm)
          (fun ha => hna (Subtype.ext ha ▸ hab))
          (Subtype.coe_ne_coe.mpr hab.ne.symm))) hp hmem
    have ho1 := openSeg_inter_iff_orient
      (hgp u u.2 w₀ w₀.2 a a.2 (Subtype.coe_ne_coe.mpr huw)
        (Subtype.coe_ne_coe.mpr ha_ne_w.symm) (Subtype.coe_ne_coe.mpr ha_ne_u.symm))
      (hgp u u.2 w₀ w₀.2 b b.2 (Subtype.coe_ne_coe.mpr huw)
        (Subtype.coe_ne_coe.mpr hb_ne_w.symm) (Subtype.coe_ne_coe.mpr hb_ne_u.symm))
      (hgp a a.2 b b.2 u u.2 (Subtype.coe_ne_coe.mpr hab.ne)
        (Subtype.coe_ne_coe.mpr hb_ne_u) (Subtype.coe_ne_coe.mpr ha_ne_u))
      (hgp a a.2 b b.2 w₀ w₀.2 (Subtype.coe_ne_coe.mpr hab.ne)
        (Subtype.coe_ne_coe.mpr hb_ne_w) (Subtype.coe_ne_coe.mpr ha_ne_w))
    have ⟨hprod1, hprod2⟩ := ho1.mp ⟨_, ⟨t, ht0, ht1, rfl⟩, hmem⟩
    have h0 := orient_eq_zero_of_mem_closedSeg (openSeg_subset_closedSeg a b hmem)
    rw [orient_affine_comb] at h0
    have hden_ne : orient a b u - orient a b w₀ ≠ 0 := by
      intro heq
      have : orient a b u = orient a b w₀ := by linarith
      rw [this] at hprod2
      nlinarith [sq_nonneg (orient a b w₀)]
    refine ⟨hden_ne, ?_, hprod1⟩
    rw [eq_div_iff hden_ne]; linarith
  -- Collect all crossing directed edges oriented with `0 < orient u w₀ e.2`!
  let X : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter (fun e =>
    G.Adj e.1 e.2 ∧ (openSeg u w₀ ∩ openSeg e.1 e.2).Nonempty ∧ 0 < orient u w₀ e.2)
  have hX_ne : X.Nonempty := by
    obtain ⟨a, b, hab, q, ⟨t, ht0, ht1, rfl⟩, hq2⟩ := hG.maximal u w₀ huw hna
    have ⟨_, _, hprod⟩ := ht_formula a b t hab ht0 ht1 hq2
    by_cases hb : 0 < orient u w₀ b
    · exact ⟨(a, b), by simp [X, hab, hb]; exact ⟨_, ⟨t, ht0, ht1, rfl⟩, hq2⟩⟩
    · have ha : 0 < orient u w₀ a := by nlinarith
      refine ⟨(b, a), ?_⟩
      simp only [X, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hab.symm, ⟨_, ⟨t, ht0, ht1, rfl⟩, by rw [openSeg_symm]; exact hq2⟩, ha⟩
  let tOf : V × V → ℝ := fun e => orient e.1 e.2 u / (orient e.1 e.2 u - orient e.1 e.2 w₀)
  obtain ⟨⟨a, b⟩, habX, hab_min⟩ := Finset.exists_min_image X tOf hX_ne
  simp only [X, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at habX
  rcases habX with ⟨hab, ⟨p₁, ⟨t₁, ht₁0, ht₁1, hp₁_eq⟩, ⟨s, hs0, hs1, hs_eq⟩⟩, hb_pos⟩
  have ⟨hden_ne, ht₁_eq, hprod⟩ := ht_formula a b t₁ hab ht₁0 ht₁1 (hp₁_eq ▸ ⟨s, hs0, hs1, hs_eq⟩)
  refine ⟨a, b, t₁, s, hab, ht₁0, ht₁1, hs0, hs1, by rw [← hp₁_eq, hs_eq], by nlinarith, hb_pos, ?_⟩
  intro x y hxy
  rw [Set.disjoint_left]
  intro q ⟨r, hr0, hr1, hr_eq⟩ hq_xy
  have hq_uw : q = ((1 - r * t₁) * u.1.1 + (r * t₁) * w₀.1.1,
      (1 - r * t₁) * u.1.2 + (r * t₁) * w₀.1.2) := by
    rw [hr_eq]; ext <;> dsimp <;> ring
  have hrt0 : 0 < r * t₁ := mul_pos hr0 ht₁0
  have hrt1 : r * t₁ < 1 := by nlinarith
  have ⟨_, hrt_eq, hprod_xy⟩ := ht_formula x y (r * t₁) hxy hrt0 hrt1 (hq_uw ▸ hq_xy)
  have hlt : r * t₁ < t₁ := by nlinarith
  by_cases hy : 0 < orient u w₀ y
  · have hmemX : (x, y) ∈ X := by
      simp only [X, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hxy, ⟨q, ⟨r * t₁, hrt0, hrt1, hq_uw⟩, hq_xy⟩, hy⟩
    have hle := hab_min (x, y) hmemX
    dsimp [tOf] at hle
    rw [← ht₁_eq, ← hrt_eq] at hle
    linarith
  · have hx : 0 < orient u w₀ x := by nlinarith
    have hmemX : (y, x) ∈ X := by
      simp only [X, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hxy.symm, ⟨q, ⟨r * t₁, hrt0, hrt1, hq_uw⟩, by rw [openSeg_symm]; exact hq_xy⟩, hx⟩
    have hle := hab_min (y, x) hmemX
    dsimp [tOf] at hle
    have hswap : orient y x u / (orient y x u - orient y x w₀) =
        orient x y u / (orient x y u - orient x y w₀) := by
      have h1 : orient y x u = -orient x y u := by unfold orient cross2 sub2; ring
      have h2 : orient y x w₀ = -orient x y w₀ := by unfold orient cross2 sub2; ring
      rw [h1, h2]
      have hne : orient x y u - orient x y w₀ ≠ 0 :=
        (ht_formula x y (r * t₁) hxy hrt0 hrt1 (hq_uw ▸ hq_xy)).1
      have hne' : -orient x y u - -orient x y w₀ ≠ 0 := by intro h; apply hne; linarith
      field_simp [hne, hne']; ring
    rw [hswap, ← ht₁_eq, ← hrt_eq] at hle
    linarith

/-- Left-Neighbor Lemma: if `(u, v)` is any pair of vertices of a maximal straight-line planar graph
in general position and some vertex lies strictly to the left of `u → v`, then `u` has a neighbor
`z` strictly to the left of `u → v`. -/
lemma left_neighbor_exists {V : Finset P2} (hgp : InGeneralPosition V)
    {G : SimpleGraph V} (hG : MaxStraightPlanar V G)
    {u v : V} (hex : ∃ w : V, 0 < orient u v w) :
    ∃ z : V, G.Adj u z ∧ 0 < orient u v z := by
  classical
  let L : Finset V := Finset.univ.filter (fun w => 0 < orient u v w)
  have hL_ne : L.Nonempty := by
    rcases hex with ⟨w, hw⟩; exact ⟨w, by simp [L, hw]⟩
  obtain ⟨w₀, hw₀L, hw₀_min⟩ :=
    Finset.exists_min_image L (fun w => ccwAngle (sub2 v u) (sub2 w u)) hL_ne
  have hw₀_pos : 0 < orient u v w₀ := by
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hw₀L; exact hw₀L
  by_cases hadj : G.Adj u w₀
  · exact ⟨w₀, hadj, hw₀_pos⟩
  · have huw₀ : u ≠ w₀ := by
      intro h; subst h; linarith [orient_self_ends u v]
    obtain ⟨a, b, t₁, s, hab, ht₁0, ht₁1, hs0, hs1, hp₁_eq, ha_neg, hb_pos, hside1⟩ :=
      closest_crossing_on_seg hgp hG huw₀ hadj
    set p₁ : P2 := ((1 - t₁) * u.1.1 + t₁ * w₀.1.1, (1 - t₁) * u.1.2 + t₁ * w₀.1.2)
    have hp₁_ab : p₁ ∈ openSeg a b := ⟨s, hs0, hs1, hp₁_eq⟩
    have ha_le : orient u v a ≤ 0 := by
      by_contra hgt; push Not at hgt
      have haL : a ∈ L := by simp [L, hgt]
      have h1 : 0 < cross2 (sub2 v u) (sub2 a u) := hgt
      have h2 : 0 < cross2 (sub2 a u) (sub2 w₀ u) := by
        change 0 < orient u a w₀; rw [orient_swap]; linarith
      have h3 : 0 < cross2 (sub2 v u) (sub2 w₀ u) := hw₀_pos
      have hadd := ccwAngle_add h1 h2 h3
      linarith [(ccwAngle_pos_lt_pi h2).1, hw₀_min a haL]
    have hp₁_uv : 0 < orient u v p₁ := by
      have : orient u v p₁ = t₁ * orient u v w₀ := by
        dsimp [p₁]; rw [orient_affine_comb, orient_self_ends]; ring
      rw [this]; exact mul_pos ht₁0 hw₀_pos
    have hb_uv : 0 < orient u v b := by
      have h1 : orient u v p₁ = (1 - s) * orient u v a + s * orient u v b := by
        rw [hp₁_eq, orient_affine_comb]
      nlinarith
    have htri : 0 < orient u p₁ b := by
      have : orient u p₁ b = t₁ * orient u w₀ b := by
        dsimp [p₁]; unfold orient cross2 sub2; ring
      rw [this]; exact mul_pos ht₁0 hb_pos
    have hp₁_on_ab : ∀ x y : V, G.Adj x y → p₁ ∈ openSeg x y →
        orient p₁ b x = 0 ∧ orient p₁ b y = 0 := by
      intro x y hxy hpxy
      have hsame : s(x, y) = s(a, b) := by
        by_contra hne
        exact Set.disjoint_left.mp (hG.disjoint_edges x y a b hxy hab hne) hpxy hp₁_ab
      have hp_a : orient p₁ b a = 0 := by
        rw [hp₁_eq]; unfold orient cross2 sub2; ring
      have hp_b : orient p₁ b b = 0 := orient_self_right p₁ b
      rw [Sym2.eq_iff] at hsame
      rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hp_a, hp_b⟩
      · exact ⟨hp_b, hp_a⟩
    have hp₁_no_vert_u : ∀ x : V, x ≠ u → orient u p₁ x = 0 → orient p₁ b x < 0 := by
      intro x hxu hor
      have hor' : orient u w₀ x = 0 := by
        have : orient u p₁ x = t₁ * orient u w₀ x := by
          dsimp [p₁]; unfold orient cross2 sub2; ring
        rw [this] at hor; nlinarith
      have hxw : x = w₀ := by
        by_contra hne
        exact hgp u u.2 w₀ w₀.2 x x.2
          (Subtype.coe_ne_coe.mpr huw₀)
          (Subtype.coe_ne_coe.mpr (Ne.symm hne))
          (Subtype.coe_ne_coe.mpr hxu.symm) hor'
      subst hxw
      have hrel : (1 - t₁) * orient p₁ b u + t₁ * orient p₁ b x = 0 := by
        have h0 : orient p₁ b p₁ = 0 := orient_self_ends p₁ b
        dsimp [p₁] at h0; rw [orient_affine_comb] at h0; exact h0
      have hu_o : 0 < orient p₁ b u := by rw [← orient_cycle]; exact htri
      nlinarith
    have hp₁_no_vert_b : ∀ x : V, x ≠ b → orient p₁ b x = 0 → orient u p₁ x < 0 := by
      intro x hxb hor
      have hor' : orient a b x = 0 := by
        have : orient p₁ b x = (1 - s) * orient a b x := by
          rw [hp₁_eq]; unfold orient cross2 sub2; ring
        rw [this] at hor; nlinarith
      have hxa : x = a := by
        by_contra hne
        exact hgp a a.2 b b.2 x x.2
          (Subtype.coe_ne_coe.mpr hab.ne)
          (Subtype.coe_ne_coe.mpr hxb.symm)
          (Subtype.coe_ne_coe.mpr (Ne.symm hne)) hor'
      subst hxa
      have : orient u p₁ x = t₁ * orient u w₀ x := by
        dsimp [p₁]; unfold orient cross2 sub2; ring
      rw [this]; nlinarith
    have hside2 : ∀ x y : V, G.Adj x y → ¬(orient p₁ b x = 0 ∧ orient p₁ b y = 0) →
        Disjoint (openSeg p₁ b) (openSeg x y) := by
      intro x y hxy hnc
      have hne : s(x, y) ≠ s(a, b) := by
        intro heq; apply hnc
        have hp_a : orient p₁ b a = 0 := by rw [hp₁_eq]; unfold orient cross2 sub2; ring
        have hp_b : orient p₁ b b = 0 := orient_self_right p₁ b
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hp_a, hp_b⟩
        · exact ⟨hp_b, hp_a⟩
      have hsub : openSeg p₁ b ⊆ openSeg a b := by
        rw [hp₁_eq]; exact openSeg_suffix_subset hs0 hs1
      exact Disjoint.mono_left hsub (hG.disjoint_edges a b x y hab hxy hne.symm)
    obtain ⟨z, hz_adj, hz_pos⟩ :=
      neighbor_in_wedge_of_uncrossed_sides hgp hG htri hp₁_on_ab hp₁_no_vert_u hp₁_no_vert_b
        hside1 hside2
    refine ⟨z, hz_adj, ?_⟩
    rcases hz_pos with rfl | htri_z
    · exact hb_uv
    · have hid : orient u p₁ b * orient u v z =
          orient b u z * orient u v p₁ + orient u p₁ z * orient u v b := by
        unfold orient cross2 sub2; ring
      have h1 : 0 < orient u p₁ z := htri_z.1
      have h2 : 0 < orient b u z := htri_z.2.2
      nlinarith

/-- Left-Triangle Lemma: every directed edge `(u, v)` with some vertex strictly to its left
bounds a unique empty CCW triangle `Δ(u, v, w)` in `G`, where `w` minimizes `ccwAngle (v-u) (w-u)`
among neighbors of `u` strictly to the left of `u → v`. -/
lemma left_triangle_exists {V : Finset P2} (hgp : InGeneralPosition V)
    {G : SimpleGraph V} (hG : MaxStraightPlanar V G)
    {u v : V} (huv : G.Adj u v) (hex : ∃ w : V, 0 < orient u v w) :
    ∃ w : V, 0 < orient u v w ∧ G.Adj u w ∧ G.Adj v w ∧
      (∀ z : V, (z : P2) ∉ openTri u v w) ∧
      (∀ z : V, G.Adj u z → 0 < orient u v z →
        ccwAngle (sub2 v u) (sub2 w u) ≤ ccwAngle (sub2 v u) (sub2 z u)) := by
  classical
  let N : Finset V := Finset.univ.filter (fun w => G.Adj u w ∧ 0 < orient u v w)
  have hN_ne : N.Nonempty := by
    obtain ⟨w, hw1, hw2⟩ := left_neighbor_exists hgp hG hex
    exact ⟨w, by simp [N, hw1, hw2]⟩
  obtain ⟨w, hwN, hw_min⟩ :=
    Finset.exists_min_image N (fun z => ccwAngle (sub2 v u) (sub2 z u)) hN_ne
  simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hwN
  rcases hwN with ⟨huw, hw_pos⟩
  have hmin_all : ∀ z : V, G.Adj u z → 0 < orient u v z →
      ccwAngle (sub2 v u) (sub2 w u) ≤ ccwAngle (sub2 v u) (sub2 z u) :=
    fun z hz1 hz2 => hw_min z (by simp [N, hz1, hz2])
  -- Helper: any vertex `z ∈ openTri u v w` has smaller angle from `u → v` than `w`, so `¬ G.Adj u z`!
  have hnot_adj_in : ∀ z : V, (z : P2) ∈ openTri u v w → ¬ G.Adj u z := by
    intro z hz hadj
    have h1 : 0 < cross2 (sub2 v u) (sub2 z u) := hz.1
    have h2 : 0 < cross2 (sub2 z u) (sub2 w u) := by
      change 0 < orient u z w; rw [orient_cycle2]; exact hz.2.2
    have h3 : 0 < cross2 (sub2 v u) (sub2 w u) := hw_pos
    have hadd := ccwAngle_add h1 h2 h3
    linarith [(ccwAngle_pos_lt_pi h2).1, hmin_all z hadj hz.1]
  -- Step 1: `openTri u v w` contains NO vertices of `V`!
  have hempty : ∀ z : V, (z : P2) ∉ openTri u v w := by
    intro z₀ hz₀
    have hna : ¬ G.Adj u z₀ := hnot_adj_in z₀ hz₀
    have huz₀ : u ≠ z₀ := by
      intro h; subst h; linarith [hz₀.1, orient_self_ends u v]
    obtain ⟨a, b, t₁, s, hab, ht₁0, ht₁1, hs0, hs1, hp₁_eq, ha_neg, hb_pos, hside1⟩ :=
      closest_crossing_on_seg hgp hG huz₀ hna
    set p₁ : P2 := ((1 - t₁) * u.1.1 + t₁ * z₀.1.1, (1 - t₁) * u.1.2 + t₁ * z₀.1.2)
    have hp₁_ab : p₁ ∈ openSeg a b := ⟨s, hs0, hs1, hp₁_eq⟩
    have hp₁_tri : p₁ ∈ openTri u v w := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp [p₁]; rw [orient_affine_comb, orient_self_ends]; nlinarith [hz₀.1]
      · dsimp [p₁]; rw [orient_affine_comb]
        have hu_o : 0 < orient v w u := by rw [← orient_cycle]; exact hw_pos
        nlinarith [hz₀.2.1]
      · dsimp [p₁]; rw [orient_affine_comb, orient_self_right]; nlinarith [hz₀.2.2]
    -- At least one endpoint `c ∈ {a, b}` has `0 < orient v w c`!
    have hex_c : ∃ c : V, (c = a ∨ c = b) ∧ 0 < orient v w c ∧ openSeg p₁ c ⊆ openSeg a b := by
      have hlin : orient v w p₁ = (1 - s) * orient v w a + s * orient v w b := by
        rw [hp₁_eq, orient_affine_comb]
      by_cases hb_vw : 0 < orient v w b
      · exact ⟨b, Or.inr rfl, hb_vw, by rw [hp₁_eq]; exact openSeg_suffix_subset hs0 hs1⟩
      · refine ⟨a, Or.inl rfl, by nlinarith [hp₁_tri.2.1], ?_⟩
        rw [hp₁_eq, openSeg_symm]; exact openSeg_prefix_subset hs0 hs1
    obtain ⟨c, hc_ab, hc_vw, hpc_sub⟩ := hex_c
    -- Show `c ∈ closedTri u v w`!
    have hc_closed : (c : P2) ∈ closedTri u v w := by
      by_contra hc_out
      obtain ⟨r, hr_seg, hr_side⟩ := openSeg_exit_tri hw_pos hp₁_tri hc_out
      have hr_ab : r ∈ openSeg a b := hpc_sub hr_seg
      rcases hr_side with hr1 | hr2 | hr3
      · -- `r ∈ closedSeg u v`:
        rcases hr1 with ⟨τ, hτ0, hτ1, rfl⟩
        by_cases h0 : τ = 0
        · subst h0
          have hreq : ((1 - (0 : ℝ)) * u.1.1 + 0 * v.1.1, (1 - (0 : ℝ)) * u.1.2 + 0 * v.1.2) = (u : P2) := by
            ext <;> dsimp <;> ring
          rw [hreq] at hr_ab; exact hG.no_vert_on_edge a b u hab hr_ab
        · by_cases h1 : τ = 1
          · subst h1
            have hreq : ((1 - (1 : ℝ)) * u.1.1 + 1 * v.1.1, (1 - (1 : ℝ)) * u.1.2 + 1 * v.1.2) = (v : P2) := by
              ext <;> dsimp <;> ring
            rw [hreq] at hr_ab; exact hG.no_vert_on_edge a b v hab hr_ab
          · have hne : s(a, b) ≠ s(u, v) := by
              intro heq
              have : orient u v p₁ = 0 := by
                rcases hp₁_ab with ⟨s', _, _, hpeq⟩
                rw [hpeq, orient_affine_comb]
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [orient_self_ends, orient_self_right]; ring
                · rw [orient_self_right, orient_self_ends]; ring
              linarith [hp₁_tri.1]
            exact Set.disjoint_left.mp (hG.disjoint_edges a b u v hab huv hne) hr_ab
              ⟨τ, lt_of_le_of_ne hτ0 (Ne.symm h0), lt_of_le_of_ne hτ1 h1, rfl⟩
      · -- `r ∈ closedSeg v w`: impossible since `p₁` and `c` both have `orient v w · > 0`!
        have h0 := orient_eq_zero_of_mem_closedSeg hr2
        rcases hr_seg with ⟨τ, hτ0, hτ1, rfl⟩
        rw [orient_affine_comb] at h0
        nlinarith [hp₁_tri.2.1]
      · -- `r ∈ closedSeg w u`:
        rcases hr3 with ⟨τ, hτ0, hτ1, rfl⟩
        by_cases h0 : τ = 0
        · subst h0
          have hreq : ((1 - (0 : ℝ)) * w.1.1 + 0 * u.1.1, (1 - (0 : ℝ)) * w.1.2 + 0 * u.1.2) = (w : P2) := by
            ext <;> dsimp <;> ring
          rw [hreq] at hr_ab; exact hG.no_vert_on_edge a b w hab hr_ab
        · by_cases h1 : τ = 1
          · subst h1
            have hreq : ((1 - (1 : ℝ)) * w.1.1 + 1 * u.1.1, (1 - (1 : ℝ)) * w.1.2 + 1 * u.1.2) = (u : P2) := by
              ext <;> dsimp <;> ring
            rw [hreq] at hr_ab; exact hG.no_vert_on_edge a b u hab hr_ab
          · have hne : s(a, b) ≠ s(w, u) := by
              intro heq
              have : orient w u p₁ = 0 := by
                rcases hp₁_ab with ⟨s', _, _, hpeq⟩
                rw [hpeq, orient_affine_comb]
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [orient_self_ends, orient_self_right]; ring
                · rw [orient_self_right, orient_self_ends]; ring
              linarith [hp₁_tri.2.2]
            exact Set.disjoint_left.mp (hG.disjoint_edges a b w u hab huw.symm hne) hr_ab
              ⟨τ, lt_of_le_of_ne hτ0 (Ne.symm h0), lt_of_le_of_ne hτ1 h1, rfl⟩
    -- Check `c ≠ u`, `c ≠ v`, `c ≠ w`, hence `c ∈ openTri u v w`!
    have hc_ne_u : c ≠ u := by
      intro h; subst h
      rcases hc_ab with rfl | rfl
      · linarith [orient_self_ends c z₀]
      · linarith [orient_self_ends c z₀]
    have hc_ne_v : c ≠ v := by intro h; subst h; linarith [orient_self_ends c w]
    have hc_ne_w : c ≠ w := by intro h; subst h; linarith [orient_self_right v c]
    have hc_tri : (c : P2) ∈ openTri u v w := by
      refine ⟨lt_of_le_of_ne hc_closed.1 ?_, hc_vw, lt_of_le_of_ne hc_closed.2.2 ?_⟩
      · intro h0
        exact hgp u u.2 v v.2 c c.2 (Subtype.coe_ne_coe.mpr huv.ne)
          (Subtype.coe_ne_coe.mpr hc_ne_v.symm) (Subtype.coe_ne_coe.mpr hc_ne_u.symm) h0.symm
      · intro h0
        exact hgp w w.2 u u.2 c c.2 (Subtype.coe_ne_coe.mpr huw.ne.symm)
          (Subtype.coe_ne_coe.mpr hc_ne_u.symm) (Subtype.coe_ne_coe.mpr hc_ne_w.symm) h0.symm
    -- Now apply `neighbor_in_wedge_of_uncrossed_sides` (if `c = b`) or `neighbor_in_wedge_cw` (if `c = a`)!
    have hp₁_on_ab : ∀ x y : V, G.Adj x y → p₁ ∈ openSeg x y →
        orient p₁ c x = 0 ∧ orient p₁ c y = 0 := by
      intro x y hxy hpxy
      have hsame : s(x, y) = s(a, b) := by
        by_contra hne
        exact Set.disjoint_left.mp (hG.disjoint_edges x y a b hxy hab hne) hpxy hp₁_ab
      have hp_a : orient p₁ c a = 0 := by
        rcases hc_ab with hca | hcb
        · rw [hca]; exact orient_self_right p₁ a
        · rw [hcb, hp₁_eq]; unfold orient cross2 sub2; ring
      have hp_b : orient p₁ c b = 0 := by
        rcases hc_ab with hca | hcb
        · rw [hca, hp₁_eq]; unfold orient cross2 sub2; ring
        · rw [hcb]; exact orient_self_right p₁ b
      rw [Sym2.eq_iff] at hsame
      rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hp_a, hp_b⟩
      · exact ⟨hp_b, hp_a⟩
    have hside2 : ∀ x y : V, G.Adj x y → ¬(orient p₁ c x = 0 ∧ orient p₁ c y = 0) →
        Disjoint (openSeg p₁ c) (openSeg x y) := by
      intro x y hxy hnc
      have hne : s(x, y) ≠ s(a, b) := by
        intro heq; apply hnc
        have hp_a : orient p₁ c a = 0 := by
          rcases hc_ab with hca | hcb
          · rw [hca]; exact orient_self_right p₁ a
          · rw [hcb, hp₁_eq]; unfold orient cross2 sub2; ring
        have hp_b : orient p₁ c b = 0 := by
          rcases hc_ab with hca | hcb
          · rw [hca, hp₁_eq]; unfold orient cross2 sub2; ring
          · rw [hcb]; exact orient_self_right p₁ b
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hp_a, hp_b⟩
        · exact ⟨hp_b, hp_a⟩
      exact Disjoint.mono_left hpc_sub (hG.disjoint_edges a b x y hab hxy hne.symm)
    -- Convexity helper: any point `q` in `openTri u p₁ c` or `openTri u c p₁` lies in `openTri u v w`!
    have htri_sub : ∀ (q : P2), (q ∈ openTri u p₁ c ∨ q ∈ openTri u c p₁) → q ∈ openTri u v w := by
      intro q hq
      -- Express `q` as positive affine combination of `u, p₁, c` using `cramer2`!
      have hex_bary : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
          q = (α * u.1.1 + β * p₁.1 + γ * c.1.1, α * u.1.2 + β * p₁.2 + γ * c.1.2) := by
        rcases hq with hq | hq
        · have hd : 0 < orient u p₁ c := by
            have := hq.1; have := hq.2.1; have := hq.2.2
            have hid : orient u p₁ c = orient u p₁ q + orient p₁ c q + orient c u q := by
              unfold orient cross2 sub2; ring
            linarith
          refine ⟨orient p₁ c q / orient u p₁ c, orient c u q / orient u p₁ c,
            orient u p₁ q / orient u p₁ c,
            div_pos hq.2.1 hd, div_pos hq.2.2 hd, div_pos hq.1 hd, ?_, ?_⟩
          · have hid : orient u p₁ c = orient u p₁ q + orient p₁ c q + orient c u q := by
              unfold orient cross2 sub2; ring
            have hne := ne_of_gt hd; field_simp [hne]; linarith
          · have hne := ne_of_gt hd
            ext <;> dsimp <;> field_simp [hne] <;> unfold orient cross2 sub2 <;> ring
        · have hd : 0 < orient u c p₁ := by
            have hid : orient u c p₁ = orient u c q + orient c p₁ q + orient p₁ u q := by
              unfold orient cross2 sub2; ring
            linarith [hq.1, hq.2.1, hq.2.2]
          refine ⟨orient c p₁ q / orient u c p₁, orient u c q / orient u c p₁,
            orient p₁ u q / orient u c p₁,
            div_pos hq.2.1 hd, div_pos hq.1 hd, div_pos hq.2.2 hd, ?_, ?_⟩
          · have hid : orient u c p₁ = orient u c q + orient c p₁ q + orient p₁ u q := by
              unfold orient cross2 sub2; ring
            have hne := ne_of_gt hd; field_simp [hne]; linarith
          · have hne := ne_of_gt hd
            ext <;> dsimp <;> field_simp [hne] <;> unfold orient cross2 sub2 <;> ring
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hex_bary
      have hlin3 : ∀ (x y : P2),
          orient x y (α * u.1.1 + β * p₁.1 + γ * c.1.1, α * u.1.2 + β * p₁.2 + γ * c.1.2) =
          α * orient x y u + β * orient x y p₁ + γ * orient x y c := by
        intro x y
        have : (1 : ℝ) = α + β + γ := hsum.symm
        unfold orient cross2 sub2
        linear_combination (x.1 * y.2 - x.2 * y.1) * this
      refine ⟨?_, ?_, ?_⟩
      · rw [hlin3, orient_self_ends]; nlinarith [hp₁_tri.1, hc_tri.1]
      · rw [hlin3]
        have hu_o : 0 < orient v w u := by rw [← orient_cycle]; exact hw_pos
        nlinarith [hp₁_tri.2.1, hc_tri.2.1]
      · rw [hlin3, orient_self_right]; nlinarith [hp₁_tri.2.2, hc_tri.2.2]
    rcases hc_ab with rfl | rfl
    · -- `c = a` (eliminated `a`, leaving `c`): `orient u p₁ c < 0`, use `neighbor_in_wedge_cw`!
      have htri_c : orient u p₁ c < 0 := by
        have : orient u p₁ c = t₁ * orient u z₀ c := by dsimp [p₁]; unfold orient cross2 sub2; ring
        rw [this]; nlinarith
      obtain ⟨z, hz_adj, hz_pos⟩ := neighbor_in_wedge_cw hgp hG htri_c hp₁_on_ab
        (by
          intro x hxu hor
          have hor' : orient u z₀ x = 0 := by
            have : orient u p₁ x = t₁ * orient u z₀ x := by dsimp [p₁]; unfold orient cross2 sub2; ring
            rw [this] at hor; nlinarith
          have hxz : x = z₀ := by
            by_contra hne
            exact hgp u u.2 z₀ z₀.2 x x.2 (Subtype.coe_ne_coe.mpr huz₀)
              (Subtype.coe_ne_coe.mpr (Ne.symm hne)) (Subtype.coe_ne_coe.mpr hxu.symm) hor'
          subst hxz
          have hrel : (1 - t₁) * orient p₁ c u + t₁ * orient p₁ c x = 0 := by
            have h0 : orient p₁ c p₁ = 0 := orient_self_ends p₁ c
            dsimp [p₁] at h0; rw [orient_affine_comb] at h0; exact h0
          have hu_o : orient p₁ c u < 0 := by rw [← orient_cycle]; exact htri_c
          nlinarith)
        (by
          intro x hxc hor
          have hor' : orient c b x = 0 := by
            have : orient p₁ c x = -s * orient c b x := by rw [hp₁_eq]; unfold orient cross2 sub2; ring
            rw [this] at hor; nlinarith
          have hxb : x = b := by
            by_contra hne
            exact hgp c c.2 b b.2 x x.2 (Subtype.coe_ne_coe.mpr hab.ne)
              (Subtype.coe_ne_coe.mpr (Ne.symm hne)) (Subtype.coe_ne_coe.mpr hxc.symm) hor'
          subst hxb
          have : orient u p₁ x = t₁ * orient u z₀ x := by dsimp [p₁]; unfold orient cross2 sub2; ring
          rw [this]; exact mul_pos ht₁0 hb_pos)
        hside1 hside2
      rcases hz_pos with rfl | hz_in
      · exact hnot_adj_in z hc_tri hz_adj
      · exact hnot_adj_in z (htri_sub z (Or.inr hz_in)) hz_adj
    · -- `c = b` (eliminated `b`, leaving `c`): `0 < orient u p₁ c`, use `neighbor_in_wedge_of_uncrossed_sides`!
      have htri_c : 0 < orient u p₁ c := by
        have : orient u p₁ c = t₁ * orient u z₀ c := by dsimp [p₁]; unfold orient cross2 sub2; ring
        rw [this]; exact mul_pos ht₁0 hb_pos
      obtain ⟨z, hz_adj, hz_pos⟩ := neighbor_in_wedge_of_uncrossed_sides hgp hG htri_c hp₁_on_ab
        (by
          intro x hxu hor
          have hor' : orient u z₀ x = 0 := by
            have : orient u p₁ x = t₁ * orient u z₀ x := by dsimp [p₁]; unfold orient cross2 sub2; ring
            rw [this] at hor; nlinarith
          have hxz : x = z₀ := by
            by_contra hne
            exact hgp u u.2 z₀ z₀.2 x x.2 (Subtype.coe_ne_coe.mpr huz₀)
              (Subtype.coe_ne_coe.mpr (Ne.symm hne)) (Subtype.coe_ne_coe.mpr hxu.symm) hor'
          subst hxz
          have hrel : (1 - t₁) * orient p₁ c u + t₁ * orient p₁ c x = 0 := by
            have h0 : orient p₁ c p₁ = 0 := orient_self_ends p₁ c
            dsimp [p₁] at h0; rw [orient_affine_comb] at h0; exact h0
          have hu_o : 0 < orient p₁ c u := by rw [← orient_cycle]; exact htri_c
          nlinarith)
        (by
          intro x hxc hor
          have hor' : orient a c x = 0 := by
            have : orient p₁ c x = (1 - s) * orient a c x := by rw [hp₁_eq]; unfold orient cross2 sub2; ring
            rw [this] at hor; nlinarith
          have hxa : x = a := by
            by_contra hne
            exact hgp a a.2 c c.2 x x.2 (Subtype.coe_ne_coe.mpr hab.ne)
              (Subtype.coe_ne_coe.mpr hxc.symm) (Subtype.coe_ne_coe.mpr (Ne.symm hne)) hor'
          subst hxa
          have : orient u p₁ x = t₁ * orient u z₀ x := by dsimp [p₁]; unfold orient cross2 sub2; ring
          rw [this]; nlinarith)
        hside1 hside2
      rcases hz_pos with rfl | hz_in
      · exact hnot_adj_in z hc_tri hz_adj
      · exact hnot_adj_in z (htri_sub z (Or.inl hz_in)) hz_adj
  -- Step 2: `G.Adj v w` (by maximality + emptiness of `openTri u v w`)!
  have hvw : G.Adj v w := by
    by_contra hna
    have hvw_ne : v ≠ w := by intro h; subst h; linarith [orient_self_right u v]
    obtain ⟨a, b, hab, q, hq1, hq2⟩ := hG.maximal v w hvw_ne hna
    -- Check if `u ∈ {a, b}`:
    by_cases hau : a = u
    · subst hau
      -- `G.Adj a b` (`a = u`), `q ∈ openSeg v w ∩ openSeg a b`:
      rcases hq1 with ⟨t, ht0, ht1, hq_vw⟩
      rcases hq2 with ⟨s, hs0, hs1, hq_ab⟩
      have h1 : 0 < orient a v b := by
        have : s * orient a v b = t * orient a v w := by
          have h := congrArg (orient a v) (hq_ab.symm.trans hq_vw)
          rw [orient_affine_comb, orient_affine_comb, orient_self_ends, orient_self_right] at h
          linarith
        nlinarith
      have h2 : 0 < orient a b w := by
        have : s * orient a b w = (1 - t) * orient a v w := by
          have h := congrArg (fun p => orient a p w) (hq_ab.symm.trans hq_vw)
          have hl : orient a ((1 - s) * a.1.1 + s * b.1.1, (1 - s) * a.1.2 + s * b.1.2) w =
              s * orient a b w := by unfold orient cross2 sub2; ring
          have hr : orient a ((1 - t) * v.1.1 + t * w.1.1, (1 - t) * v.1.2 + t * w.1.2) w =
              (1 - t) * orient a v w := by unfold orient cross2 sub2; ring
          linarith
        nlinarith
      have hadd := ccwAngle_add (u := sub2 v a) (v := sub2 b a) (w := sub2 w a) h1 h2 hw_pos
      linarith [(ccwAngle_pos_lt_pi h2).1, hmin_all b hab h1]
    · by_cases hbu : b = u
      · subst hbu
        rw [openSeg_symm] at hq2
        rcases hq1 with ⟨t, ht0, ht1, hq_vw⟩
        rcases hq2 with ⟨s, hs0, hs1, hq_ba⟩
        have h1 : 0 < orient b v a := by
          have : s * orient b v a = t * orient b v w := by
            have h := congrArg (orient b v) (hq_ba.symm.trans hq_vw)
            rw [orient_affine_comb, orient_affine_comb, orient_self_ends, orient_self_right] at h
            linarith
          nlinarith
        have h2 : 0 < orient b a w := by
          have : s * orient b a w = (1 - t) * orient b v w := by
            have h := congrArg (fun p => orient b p w) (hq_ba.symm.trans hq_vw)
            have hl : orient b ((1 - s) * b.1.1 + s * a.1.1, (1 - s) * b.1.2 + s * a.1.2) w =
                s * orient b a w := by unfold orient cross2 sub2; ring
            have hr : orient b ((1 - t) * v.1.1 + t * w.1.1, (1 - t) * v.1.2 + t * w.1.2) w =
                (1 - t) * orient b v w := by unfold orient cross2 sub2; ring
            linarith
          nlinarith
        have hadd := ccwAngle_add (u := sub2 v b) (v := sub2 a b) (w := sub2 w b) h1 h2 hw_pos
        linarith [(ccwAngle_pos_lt_pi h2).1, hmin_all a hab.symm h1]
      · -- Neither `a` nor `b` equals `u`; also neither equals `v` or `w` (by `openSeg_disjoint_shared` + `hgp`)!
        have ha_ne_v : a ≠ v := by
          intro h; subst h
          exact Set.disjoint_left.mp (openSeg_disjoint_shared
            (hgp a a.2 w w.2 b b.2 (Subtype.coe_ne_coe.mpr hvw_ne)
              (fun hb => hna (Subtype.ext hb.symm ▸ hab))
              (Subtype.coe_ne_coe.mpr hab.ne))) hq1 hq2
        have hb_ne_v : b ≠ v := by
          intro h; subst h; rw [openSeg_symm] at hq2
          exact Set.disjoint_left.mp (openSeg_disjoint_shared
            (hgp b b.2 w w.2 a a.2 (Subtype.coe_ne_coe.mpr hvw_ne)
              (fun ha => hna (Subtype.ext ha.symm ▸ hab.symm))
              (Subtype.coe_ne_coe.mpr hab.ne.symm))) hq1 hq2
        have ha_ne_w : a ≠ w := by
          intro h; subst h; rw [openSeg_symm v a] at hq1
          exact Set.disjoint_left.mp (openSeg_disjoint_shared
            (hgp a a.2 v v.2 b b.2 (Subtype.coe_ne_coe.mpr hvw_ne.symm)
              (fun hb => hna (Subtype.ext hb ▸ hab.symm))
              (Subtype.coe_ne_coe.mpr hab.ne))) hq1 hq2
        have hb_ne_w : b ≠ w := by
          intro h; subst h; rw [openSeg_symm v b] at hq1; rw [openSeg_symm a b] at hq2
          exact Set.disjoint_left.mp (openSeg_disjoint_shared
            (hgp b b.2 v v.2 a a.2 (Subtype.coe_ne_coe.mpr hvw_ne.symm)
              (fun ha => hna (Subtype.ext ha ▸ hab))
              (Subtype.coe_ne_coe.mpr hab.ne.symm))) hq1 hq2
        have hoa_ne : orient v w a ≠ 0 := hgp v v.2 w w.2 a a.2
          (Subtype.coe_ne_coe.mpr hvw_ne) (Subtype.coe_ne_coe.mpr ha_ne_w.symm) (Subtype.coe_ne_coe.mpr ha_ne_v.symm)
        have hprod : orient v w a * orient v w b < 0 := by
          rcases hq2 with ⟨s, hs0, hs1, rfl⟩
          have h0 := orient_eq_zero_of_mem_closedSeg (openSeg_subset_closedSeg v w hq1)
          rw [orient_affine_comb] at h0
          have : s * orient v w b = -(1 - s) * orient v w a := by linarith
          have hmul : s * (orient v w a * orient v w b) = -(1 - s) * (orient v w a) ^ 2 := by
            linear_combination orient v w a * this
          nlinarith [sq_pos_of_ne_zero hoa_ne]
        have hex_c : ∃ c : V, (c = a ∨ c = b) ∧ 0 < orient v w c ∧ openSeg q c ⊆ openSeg a b := by
          rcases hq2 with ⟨s, hs0, hs1, rfl⟩
          rcases lt_or_gt_of_ne hoa_ne with hlt | hgt
          · exact ⟨b, Or.inr rfl, by nlinarith, openSeg_suffix_subset hs0 hs1⟩
          · exact ⟨a, Or.inl rfl, hgt, by rw [openSeg_symm]; exact openSeg_prefix_subset hs0 hs1⟩
        obtain ⟨c, hc_ab, hc_vw, hqc_sub⟩ := hex_c
        -- For tiny `ε ∈ (0, 1)`, `qε = (1 - ε) q + ε c ∈ openTri u v w`!
        have hq_uv : 0 < orient u v q := by
          rcases hq1 with ⟨t, ht0, _, rfl⟩
          rw [orient_affine_comb, orient_self_right]; nlinarith
        have hq_wu : 0 < orient w u q := by
          rcases hq1 with ⟨t, _, ht1, rfl⟩
          rw [orient_affine_comb, orient_self_ends]
          have : orient w u v = orient u v w := (orient_cycle2 u v w).symm
          nlinarith
        have hq_vw : orient v w q = 0 := orient_eq_zero_of_mem_closedSeg (openSeg_subset_closedSeg v w hq1)
        let e1 : ℝ := if orient u v c < 0 then orient u v q / (2 * (orient u v q - orient u v c)) else 1 / 2
        let e2 : ℝ := if orient w u c < 0 then orient w u q / (2 * (orient w u q - orient w u c)) else 1 / 2
        set ε := min (1 / 2) (min e1 e2)
        have he1 : 0 < e1 := by dsimp [e1]; split_ifs with h; exact div_pos hq_uv (by linarith); norm_num
        have he2 : 0 < e2 := by dsimp [e2]; split_ifs with h; exact div_pos hq_wu (by linarith); norm_num
        have hε0 : 0 < ε := lt_min (by norm_num) (lt_min he1 he2)
        have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        set qε : P2 := ((1 - ε) * q.1 + ε * c.1.1, (1 - ε) * q.2 + ε * c.1.2)
        have hqε_tri : qε ∈ openTri u v w := by
          refine ⟨?_, ?_, ?_⟩
          · rw [orient_affine_comb]
            have hle1 : ε ≤ e1 := le_trans (min_le_right _ _) (min_le_left _ _)
            dsimp [e1] at hle1; split_ifs at hle1 with h
            · have := (le_div_iff₀ (by linarith : 0 < 2 * (orient u v q - orient u v c))).mp hle1
              nlinarith
            · push Not at h; nlinarith
          · rw [orient_affine_comb, hq_vw]; nlinarith
          · rw [orient_affine_comb]
            have hle2 : ε ≤ e2 := le_trans (min_le_right _ _) (min_le_right _ _)
            dsimp [e2] at hle2; split_ifs at hle2 with h
            · have := (le_div_iff₀ (by linarith : 0 < 2 * (orient w u q - orient w u c))).mp hle2
              nlinarith
            · push Not at h; nlinarith
        have hc_closed : (c : P2) ∈ closedTri u v w := by
          by_contra hc_out
          obtain ⟨r, hr_seg, hr_side⟩ := openSeg_exit_tri hw_pos hqε_tri hc_out
          have hr_ab : r ∈ openSeg a b := hqc_sub (openSeg_suffix_subset hε0 hε1 hr_seg)
          rcases hr_side with hr1 | hr2 | hr3
          · rcases hr1 with ⟨τ, hτ0, hτ1, rfl⟩
            by_cases h0 : τ = 0
            · subst h0
              have hreq : ((1 - (0 : ℝ)) * u.1.1 + 0 * v.1.1, (1 - (0 : ℝ)) * u.1.2 + 0 * v.1.2) = (u : P2) := by
                ext <;> dsimp <;> ring
              rw [hreq] at hr_ab; exact hG.no_vert_on_edge a b u hab hr_ab
            · by_cases h1 : τ = 1
              · subst h1
                have hreq : ((1 - (1 : ℝ)) * u.1.1 + 1 * v.1.1, (1 - (1 : ℝ)) * u.1.2 + 1 * v.1.2) = (v : P2) := by
                  ext <;> dsimp <;> ring
                rw [hreq] at hr_ab; exact hG.no_vert_on_edge a b v hab hr_ab
              · have hne : s(a, b) ≠ s(u, v) := by
                  intro heq; rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
                exact Set.disjoint_left.mp (hG.disjoint_edges a b u v hab huv hne) hr_ab
                  ⟨τ, lt_of_le_of_ne hτ0 (Ne.symm h0), lt_of_le_of_ne hτ1 h1, rfl⟩
          · have h0 := orient_eq_zero_of_mem_closedSeg hr2
            rcases hr_seg with ⟨τ, hτ0, hτ1, rfl⟩
            rw [orient_affine_comb] at h0
            nlinarith [hqε_tri.2.1]
          · rcases hr3 with ⟨τ, hτ0, hτ1, rfl⟩
            by_cases h0 : τ = 0
            · subst h0
              have hreq : ((1 - (0 : ℝ)) * w.1.1 + 0 * u.1.1, (1 - (0 : ℝ)) * w.1.2 + 0 * u.1.2) = (w : P2) := by
                ext <;> dsimp <;> ring
              rw [hreq] at hr_ab; exact hG.no_vert_on_edge a b w hab hr_ab
            · by_cases h1 : τ = 1
              · subst h1
                have hreq : ((1 - (1 : ℝ)) * w.1.1 + 1 * u.1.1, (1 - (1 : ℝ)) * w.1.2 + 1 * u.1.2) = (u : P2) := by
                  ext <;> dsimp <;> ring
                rw [hreq] at hr_ab; exact hG.no_vert_on_edge a b u hab hr_ab
              · have hne : s(a, b) ≠ s(w, u) := by
                  intro heq; rw [Sym2.eq_iff] at heq
                  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
                exact Set.disjoint_left.mp (hG.disjoint_edges a b w u hab huw.symm hne) hr_ab
                  ⟨τ, lt_of_le_of_ne hτ0 (Ne.symm h0), lt_of_le_of_ne hτ1 h1, rfl⟩
        have hc_ne_u : c ≠ u := by rcases hc_ab with rfl | rfl; exact hau; exact hbu
        have hc_ne_v : c ≠ v := by rcases hc_ab with rfl | rfl; exact ha_ne_v; exact hb_ne_v
        have hc_ne_w : c ≠ w := by rcases hc_ab with rfl | rfl; exact ha_ne_w; exact hb_ne_w
        have hc_tri : (c : P2) ∈ openTri u v w := by
          refine ⟨lt_of_le_of_ne hc_closed.1 ?_, hc_vw, lt_of_le_of_ne hc_closed.2.2 ?_⟩
          · intro h0
            exact hgp u u.2 v v.2 c c.2 (Subtype.coe_ne_coe.mpr huv.ne)
              (Subtype.coe_ne_coe.mpr hc_ne_v.symm) (Subtype.coe_ne_coe.mpr hc_ne_u.symm) h0.symm
          · intro h0
            exact hgp w w.2 u u.2 c c.2 (Subtype.coe_ne_coe.mpr huw.ne.symm)
              (Subtype.coe_ne_coe.mpr hc_ne_u.symm) (Subtype.coe_ne_coe.mpr hc_ne_w.symm) h0.symm
        exact hempty c hc_tri
  exact ⟨w, hw_pos, huw, hvw, hempty, hmin_all⟩

/-- Uniqueness of the empty CCW triangle on the left of a directed edge `(u, v)`. -/
lemma empty_left_triangle_unique {V : Finset P2} (hgp : InGeneralPosition V)
    {G : SimpleGraph V} (hG : StraightPlanar V G)
    {u v w₁ w₂ : V}
    (ho1 : 0 < orient u v w₁) (hu1 : G.Adj u w₁) (hv1 : G.Adj v w₁)
    (he1 : ∀ z : V, (z : P2) ∉ openTri u v w₁)
    (ho2 : 0 < orient u v w₂) (hu2 : G.Adj u w₂) (hv2 : G.Adj v w₂)
    (he2 : ∀ z : V, (z : P2) ∉ openTri u v w₂) : w₁ = w₂ := by
  by_contra hne
  have huv_ne : u ≠ v := by intro h; subst h; linarith [orient_self_left u w₁]
  have huw1 : u ≠ w₁ := hu1.ne
  have huw2 : u ≠ w₂ := hu2.ne
  have hvw1 : v ≠ w₁ := hv1.ne
  have hvw2 : v ≠ w₂ := hv2.ne
  have hor_ne : orient u w₁ w₂ ≠ 0 := hgp u u.2 w₁ w₁.2 w₂ w₂.2
    (Subtype.coe_ne_coe.mpr huw1) (Subtype.coe_ne_coe.mpr hne) (Subtype.coe_ne_coe.mpr huw2)
  -- Helper for WLOG `0 < orient u w₁ w₂`:
  have hcase : ∀ (a b : V), 0 < orient u v a → 0 < orient u v b →
      G.Adj u a → G.Adj v b → (∀ z : V, (z : P2) ∉ openTri u v b) →
      a ≠ b → 0 < orient u a b → False := by
    intro a b hoa hob hua hvb heb hab hpos
    have hvb_ne : v ≠ b := hvb.ne
    have hba_ne : b ≠ a := hab.symm
    have hva_ne : v ≠ a := by intro h; subst h; linarith [orient_self_right u v]
    have hne0 : orient v b a ≠ 0 := hgp v v.2 b b.2 a a.2
      (Subtype.coe_ne_coe.mpr hvb_ne) (Subtype.coe_ne_coe.mpr hba_ne) (Subtype.coe_ne_coe.mpr hva_ne)
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · -- `orient v b a < 0`: `openSeg u a` and `openSeg v b` cross!
      have hinter := (openSeg_inter_iff_orient
        (hgp u u.2 a a.2 v v.2 (Subtype.coe_ne_coe.mpr hua.ne)
          (Subtype.coe_ne_coe.mpr hva_ne.symm) (Subtype.coe_ne_coe.mpr huv_ne))
        (hgp u u.2 a a.2 b b.2 (Subtype.coe_ne_coe.mpr hua.ne)
          (Subtype.coe_ne_coe.mpr hab) (Subtype.coe_ne_coe.mpr (by
            intro h; rw [h] at hob; linarith [orient_self_ends b v])))
        (hgp v v.2 b b.2 u u.2 (Subtype.coe_ne_coe.mpr hvb_ne)
          (Subtype.coe_ne_coe.mpr (by
            intro h; rw [h] at hob; linarith [orient_self_ends u v]))
          (Subtype.coe_ne_coe.mpr huv_ne.symm))
        (hgp v v.2 b b.2 a a.2 (Subtype.coe_ne_coe.mpr hvb_ne)
          (Subtype.coe_ne_coe.mpr hba_ne) (Subtype.coe_ne_coe.mpr hva_ne))).mpr
        ⟨by have := orient_swap u v a; nlinarith, by have := orient_cycle u v b; nlinarith⟩
      rcases hinter with ⟨q, hq1, hq2⟩
      have hne_s : s(u, a) ≠ s(v, b) := by
        intro heq; rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact huv_ne h1
        · exact hva_ne h2.symm
      exact Set.disjoint_left.mp (hG.disjoint_edges u a v b hua hvb hne_s) hq1 hq2
    · -- `0 < orient v b a`: then `a ∈ openTri u v b`, contradicting `heb`!
      exact heb a ⟨hoa, hgt, by rw [orient_cycle]; exact hpos⟩
  rcases lt_or_gt_of_ne hor_ne with hlt | hgt
  · exact hcase w₂ w₁ ho2 ho1 hu2 hv1 he1 (Ne.symm hne) (by rw [orient_swap]; linarith)
  · exact hcase w₁ w₂ ho1 ho2 hu1 hv2 he2 hne hgt

/-- Right-Neighbor Lemma (reflection mirror of `left_neighbor_exists`): if some vertex lies
strictly to the right of `u → v`, then `u` has a neighbor strictly to the right of `u → v`. -/
lemma right_neighbor_exists {V : Finset P2} (hgp : InGeneralPosition V)
    {G : SimpleGraph V} (hG : MaxStraightPlanar V G)
    {u v : V} (hex : ∃ w : V, orient u v w < 0) :
    ∃ z : V, G.Adj u z ∧ orient u v z < 0 := by
  classical
  let V' : Finset P2 := V.image reflectY
  let eV : V ≃ V' :=
    { toFun := fun x => ⟨reflectY x.1, Finset.mem_image_of_mem reflectY x.2⟩
      invFun := fun y => ⟨reflectY y.1, by
        rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxy⟩
        rw [← hxy, reflectY_invol]; exact hx⟩
      left_inv := fun x => Subtype.ext (reflectY_invol x.1)
      right_inv := fun y => Subtype.ext (reflectY_invol y.1) }
  let G' : SimpleGraph V' := G.map eV.toEmbedding
  have hG'_adj : ∀ x y : V', G'.Adj x y ↔ G.Adj (eV.symm x) (eV.symm y) := by
    intro x y
    constructor
    · rintro ⟨_, a, b, hab, rfl, rfl⟩; simpa using hab
    · intro h
      exact ⟨fun heq => h.ne (congrArg eV.symm heq), eV.symm x, eV.symm y, h,
        eV.apply_symm_apply x, eV.apply_symm_apply y⟩
  have hgp' : InGeneralPosition V' := by
    intro a ha b hb c hc hab hbc hac
    rcases Finset.mem_image.mp ha with ⟨a0, ha0, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b0, hb0, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨c0, hc0, rfl⟩
    rw [orient_reflectY]
    exact neg_ne_zero.mpr (hgp a0 ha0 b0 hb0 c0 hc0
      (fun h => hab (congrArg reflectY h)) (fun h => hbc (congrArg reflectY h))
      (fun h => hac (congrArg reflectY h)))
  have hG' : MaxStraightPlanar V' G' := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x y w hxy hw
      rw [hG'_adj] at hxy
      have hw' : (eV.symm w : P2) ∈ openSeg (eV.symm x) (eV.symm y) := by
        rw [← mem_openSeg_reflectY]
        have hx : reflectY (eV.symm x : P2) = (x : P2) := congrArg Subtype.val (eV.apply_symm_apply x)
        have hy : reflectY (eV.symm y : P2) = (y : P2) := congrArg Subtype.val (eV.apply_symm_apply y)
        have hww : reflectY (eV.symm w : P2) = (w : P2) := congrArg Subtype.val (eV.apply_symm_apply w)
        rwa [hx, hy, hww]
      exact hG.no_vert_on_edge _ _ _ hxy hw'
    · intro x₁ y₁ x₂ y₂ h1 h2 hne
      rw [hG'_adj] at h1 h2
      have hne' : s(eV.symm x₁, eV.symm y₁) ≠ s(eV.symm x₂, eV.symm y₂) := by
        intro heq; apply hne
        rw [Sym2.eq_iff] at heq ⊢
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨eV.symm.injective ha, eV.symm.injective hb⟩
        · exact Or.inr ⟨eV.symm.injective ha, eV.symm.injective hb⟩
      rw [Set.disjoint_left]
      intro q hq1 hq2
      have hq1' : reflectY q ∈ openSeg (eV.symm x₁) (eV.symm y₁) := by
        rw [← mem_openSeg_reflectY, reflectY_invol]
        have hx : reflectY (eV.symm x₁ : P2) = (x₁ : P2) := congrArg Subtype.val (eV.apply_symm_apply x₁)
        have hy : reflectY (eV.symm y₁ : P2) = (y₁ : P2) := congrArg Subtype.val (eV.apply_symm_apply y₁)
        rwa [hx, hy]
      have hq2' : reflectY q ∈ openSeg (eV.symm x₂) (eV.symm y₂) := by
        rw [← mem_openSeg_reflectY, reflectY_invol]
        have hx : reflectY (eV.symm x₂ : P2) = (x₂ : P2) := congrArg Subtype.val (eV.apply_symm_apply x₂)
        have hy : reflectY (eV.symm y₂ : P2) = (y₂ : P2) := congrArg Subtype.val (eV.apply_symm_apply y₂)
        rwa [hx, hy]
      exact Set.disjoint_left.mp (hG.disjoint_edges _ _ _ _ h1 h2 hne') hq1' hq2'
    · intro x y hne hna
      have hna' : ¬ G.Adj (eV.symm x) (eV.symm y) := fun h => hna ((hG'_adj x y).mpr h)
      obtain ⟨a, c, hac, q, hq1, hq2⟩ := hG.maximal _ _ (fun h => hne (eV.symm.injective h)) hna'
      refine ⟨eV a, eV c, (hG'_adj _ _).mpr (by simpa using hac), reflectY q, ?_, ?_⟩
      · have hx : (x : P2) = reflectY (eV.symm x : P2) := (congrArg Subtype.val (eV.apply_symm_apply x)).symm
        have hy : (y : P2) = reflectY (eV.symm y : P2) := (congrArg Subtype.val (eV.apply_symm_apply y)).symm
        rw [hx, hy, mem_openSeg_reflectY]; exact hq1
      · exact mem_openSeg_reflectY.mpr hq2
  rcases hex with ⟨w, hw⟩
  obtain ⟨z', hz'_adj, hz'_pos⟩ := left_neighbor_exists hgp' hG' (u := eV u) (v := eV v)
    ⟨eV w, by change 0 < orient (reflectY u) (reflectY v) (reflectY w); rw [orient_reflectY]; linarith⟩
  refine ⟨eV.symm z', by rw [hG'_adj] at hz'_adj; simpa using hz'_adj, ?_⟩
  have hzeq : (z' : P2) = reflectY (eV.symm z' : P2) := (congrArg Subtype.val (eV.apply_symm_apply z')).symm
  change 0 < orient (reflectY u) (reflectY v) (z' : P2) at hz'_pos
  rw [hzeq, orient_reflectY] at hz'_pos
  linarith

/-- In a maximal straight-line planar graph on `≥ 3` vertices in general position, every vertex
has degree at least `2`. -/
lemma vertex_deg_ge_two {V : Finset P2} (hgp : InGeneralPosition V)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : MaxStraightPlanar V G) (hV : 3 ≤ V.card) (u : V) :
    2 ≤ (Finset.univ.filter (fun v : V => G.Adj u v)).card := by
  classical
  -- Step 1: pick two other distinct vertices `v₁, v₂` distinct from `u`:
  have hex1 : ∃ v₁ : V, v₁ ≠ u := by
    by_contra h; push Not at h
    have hle : Fintype.card V ≤ 1 := by
      have : (Finset.univ : Finset V) ⊆ {u} := fun x _ => Finset.mem_singleton.mpr (h x)
      have := Finset.card_le_card this
      simpa using this
    rw [Fintype.card_coe] at hle; omega
  obtain ⟨v₁, hv₁u⟩ := hex1
  have hex2 : ∃ v₂ : V, v₂ ≠ u ∧ v₂ ≠ v₁ := by
    by_contra h; push Not at h
    have hle : Fintype.card V ≤ 2 := by
      have : (Finset.univ : Finset V) ⊆ {u, v₁} := by
        intro x _; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hx : x = u
        · exact Or.inl hx
        · exact Or.inr (h x hx)
      have := le_trans (Finset.card_le_card this) (Finset.card_le_two)
      simpa using this
    rw [Fintype.card_coe] at hle; omega
  obtain ⟨v₂, hv₂u, hv₂v₁⟩ := hex2
  -- By `hgp`, `orient u v₁ v₂ ≠ 0`, so `u` has at least one neighbor `a`!
  have hex_a : ∃ a : V, G.Adj u a := by
    have hne := hgp u u.2 v₁ v₁.2 v₂ v₂.2 (Subtype.coe_ne_coe.mpr hv₁u.symm)
      (Subtype.coe_ne_coe.mpr hv₂v₁.symm) (Subtype.coe_ne_coe.mpr hv₂u.symm)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨a, ha, _⟩ := right_neighbor_exists hgp hG ⟨v₂, hlt⟩; exact ⟨a, ha⟩
    · obtain ⟨a, ha, _⟩ := left_neighbor_exists hgp hG ⟨v₂, hgt⟩; exact ⟨a, ha⟩
  obtain ⟨a, ha⟩ := hex_a
  -- Now pick `w ∉ {u, a}`: either `orient u a w > 0` or `orient u a w < 0`, giving a second neighbor `b ≠ a`!
  have hex_w : ∃ w : V, w ≠ u ∧ w ≠ a := by
    by_contra h; push Not at h
    have hle : Fintype.card V ≤ 2 := by
      have : (Finset.univ : Finset V) ⊆ {u, a} := by
        intro x _; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hx : x = u; exact Or.inl hx; exact Or.inr (h x hx)
      have := le_trans (Finset.card_le_card this) Finset.card_le_two
      simpa using this
    rw [Fintype.card_coe] at hle; omega
  obtain ⟨w, hwu, hwa⟩ := hex_w
  have hne := hgp u u.2 a a.2 w w.2 (Subtype.coe_ne_coe.mpr ha.ne)
    (Subtype.coe_ne_coe.mpr hwa.symm) (Subtype.coe_ne_coe.mpr hwu.symm)
  have hex_b : ∃ b : V, G.Adj u b ∧ b ≠ a := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨b, hb, hbo⟩ := right_neighbor_exists hgp hG ⟨w, hlt⟩
      exact ⟨b, hb, fun h => by subst h; linarith [orient_self_right u b]⟩
    · obtain ⟨b, hb, hbo⟩ := left_neighbor_exists hgp hG ⟨w, hgt⟩
      exact ⟨b, hb, fun h => by subst h; linarith [orient_self_right u b]⟩
  obtain ⟨b, hb, hba⟩ := hex_b
  have hsub : ({a, b} : Finset V) ⊆ Finset.univ.filter (fun v => G.Adj u v) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl; exact ha; exact hb
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hba.symm] at this

@[simp] lemma toC_re (p : P2) : (toC p).re = p.1 := rfl
@[simp] lemma toC_im (p : P2) : (toC p).im = p.2 := rfl

/-- For `V` in general position and fixed `u : V`, `v ↦ polarAngle (sub2 v u)` is injective on `V \ {u}`. -/
lemma polarAngle_sub2_inj {V : Finset P2} (hgp : InGeneralPosition V)
    {u v₁ v₂ : V} (hv₁ : v₁ ≠ u) (hv₂ : v₂ ≠ u)
    (heq : polarAngle (sub2 v₁ u) = polarAngle (sub2 v₂ u)) : v₁ = v₂ := by
  by_contra hne
  have h1 : sub2 v₁ u ≠ (0, 0) := by
    intro h; apply hv₁; apply Subtype.ext; unfold sub2 at h
    exact Prod.ext (by linarith [congrArg Prod.fst h]) (by linarith [congrArg Prod.snd h])
  have h2 : sub2 v₂ u ≠ (0, 0) := by
    intro h; apply hv₂; apply Subtype.ext; unfold sub2 at h
    exact Prod.ext (by linarith [congrArg Prod.fst h]) (by linarith [congrArg Prod.snd h])
  have hexp1 := exp_I_polarAngle h1
  have hexp2 := exp_I_polarAngle h2
  rw [heq] at hexp1
  have hdiv : toC (sub2 v₁ u) / (‖toC (sub2 v₁ u)‖ : ℂ) =
      toC (sub2 v₂ u) / (‖toC (sub2 v₂ u)‖ : ℂ) := hexp1.symm.trans hexp2
  have hn1 : ‖toC (sub2 v₁ u)‖ ≠ 0 := norm_ne_zero_iff.mpr (toC_ne_zero h1)
  have hn2 : ‖toC (sub2 v₂ u)‖ ≠ 0 := norm_ne_zero_iff.mpr (toC_ne_zero h2)
  have hre := congrArg Complex.re hdiv
  have him := congrArg Complex.im hdiv
  simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, toC_re, toC_im] at hre him
  have hcross : orient u v₁ v₂ = 0 := by
    unfold orient cross2
    have hr : (sub2 v₁ u).1 * ‖toC (sub2 v₂ u)‖ = (sub2 v₂ u).1 * ‖toC (sub2 v₁ u)‖ := by
      field_simp [hn1, hn2] at hre; linarith
    have hi : (sub2 v₁ u).2 * ‖toC (sub2 v₂ u)‖ = (sub2 v₂ u).2 * ‖toC (sub2 v₁ u)‖ := by
      field_simp [hn1, hn2] at him; linarith
    have hmul : ((sub2 v₁ u).1 * (sub2 v₂ u).2 - (sub2 v₁ u).2 * (sub2 v₂ u).1) * ‖toC (sub2 v₂ u)‖ = 0 := by
      linear_combination (sub2 v₂ u).2 * hr - (sub2 v₂ u).1 * hi
    exact (mul_eq_zero.mp hmul).resolve_right hn2
  exact hgp u u.2 v₁ v₁.2 v₂ v₂.2 (Subtype.coe_ne_coe.mpr hv₁.symm)
    (Subtype.coe_ne_coe.mpr hne) (Subtype.coe_ne_coe.mpr hv₂.symm) hcross

/-- Ordered empty CCW triangles in `G`. -/
noncomputable def emptyTriSet (V : Finset P2) (G : SimpleGraph V) : Finset (V × V × V) :=
  @Finset.filter (V × V × V) (fun t =>
    0 < orient t.1 t.2.1 t.2.2 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1 ∧
    ∀ z : V, (z : P2) ∉ openTri t.1 t.2.1 t.2.2) (Classical.decPred _)
    (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ))

/-- Exterior turning angle identity: when `orient u v v' < 0` and `gap = (polarAngle(v'-u) - polarAngle(v-u)) mod 2π ∈ (π, 2π)`,
we have `gap = π + ccwAngle (sub2 u v) (sub2 v' u)`. -/
lemma reflex_gap_eq_pi_add_ext {u v v' : P2} (h : orient u v v' < 0) :
    (if polarAngle (sub2 v u) < polarAngle (sub2 v' u)
      then polarAngle (sub2 v' u) - polarAngle (sub2 v u)
      else polarAngle (sub2 v' u) - polarAngle (sub2 v u) + 2 * Real.pi) =
    Real.pi + ccwAngle (sub2 u v) (sub2 v' u) := by
  have hrev : 0 < cross2 (sub2 v' u) (sub2 v u) := by
    change 0 < orient u v' v; rw [orient_swap]; linarith
  have hext_pos : 0 < cross2 (sub2 u v) (sub2 v' u) := by
    have : cross2 (sub2 u v) (sub2 v' u) = -orient u v v' := by unfold orient cross2 sub2; ring
    linarith
  have hccw_rev := ccwAngle_pos_lt_pi hrev
  have hccw_ext := ccwAngle_pos_lt_pi hext_pos
  have hvu_ne : sub2 v u ≠ (0, 0) := cross2_ne_zero_right (ne_of_gt hrev)
  have huv_ne : sub2 u v ≠ (0, 0) := cross2_ne_zero_left (ne_of_gt hext_pos)
  have hv'u_ne : sub2 v' u ≠ (0, 0) := cross2_ne_zero_left (ne_of_gt hrev)
  -- Check `gap + ccwAngle (v'-u) (v-u) = 2π`!
  have hsum2pi :
      (if polarAngle (sub2 v u) < polarAngle (sub2 v' u)
        then polarAngle (sub2 v' u) - polarAngle (sub2 v u)
        else polarAngle (sub2 v' u) - polarAngle (sub2 v u) + 2 * Real.pi) +
      ccwAngle (sub2 v' u) (sub2 v u) = 2 * Real.pi := by
    rw [ccwAngle_eq_polarAngle_sub hrev]
    have hneq : polarAngle (sub2 v u) ≠ polarAngle (sub2 v' u) := by
      intro heq
      have h1 := exp_I_polarAngle hvu_ne
      have h2 := exp_I_polarAngle hv'u_ne
      rw [heq] at h1
      have hdiv := h1.symm.trans h2
      have hn1 : ‖toC (sub2 v u)‖ ≠ 0 := norm_ne_zero_iff.mpr (toC_ne_zero hvu_ne)
      have hn2 : ‖toC (sub2 v' u)‖ ≠ 0 := norm_ne_zero_iff.mpr (toC_ne_zero hv'u_ne)
      have hre := congrArg Complex.re hdiv
      have him := congrArg Complex.im hdiv
      simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, toC_re, toC_im] at hre him
      have hr : (sub2 v u).1 * ‖toC (sub2 v' u)‖ = (sub2 v' u).1 * ‖toC (sub2 v u)‖ := by
        field_simp [hn1, hn2] at hre; linarith
      have hi : (sub2 v u).2 * ‖toC (sub2 v' u)‖ = (sub2 v' u).2 * ‖toC (sub2 v u)‖ := by
        field_simp [hn1, hn2] at him; linarith
      have h0 : orient u v v' * ‖toC (sub2 v' u)‖ = 0 := by
        unfold orient cross2; linear_combination (sub2 v' u).2 * hr - (sub2 v' u).1 * hi
      have := (mul_eq_zero.mp h0).resolve_right hn2
      linarith
    split_ifs with h1 h2 h3
    · linarith
    · ring
    · ring
    · exact absurd (le_antisymm (le_of_not_gt h3) (le_of_not_gt h1)) hneq
  set gap := if polarAngle (sub2 v u) < polarAngle (sub2 v' u)
      then polarAngle (sub2 v' u) - polarAngle (sub2 v u)
      else polarAngle (sub2 v' u) - polarAngle (sub2 v u) + 2 * Real.pi
  have hgap_gt : Real.pi < gap := by linarith
  have hgap_lt : gap < 2 * Real.pi := by linarith
  -- Compare `exp(I * gap)` and `exp(I * (π + ccwAngle (sub2 u v) (sub2 v' u)))`!
  have hexp_gap : Complex.exp (Complex.I * ↑gap) =
      Complex.exp (Complex.I * (polarAngle (sub2 v' u) - polarAngle (sub2 v u))) := by
    dsimp [gap]; split_ifs
    · push_cast; rfl
    · push_cast; rw [mul_add, Complex.exp_add]
      have h2pi : Complex.exp (Complex.I * (2 * Real.pi)) = 1 := by
        rw [mul_comm]; exact Complex.exp_two_pi_mul_I
      rw [h2pi, mul_one]
  have hexp_rhs : Complex.exp (Complex.I * ↑(Real.pi + ccwAngle (sub2 u v) (sub2 v' u))) =
      Complex.exp (Complex.I * (polarAngle (sub2 v' u) - polarAngle (sub2 v u))) := by
    push_cast
    rw [mul_add, Complex.exp_add]
    have hpi : Complex.exp (Complex.I * Real.pi) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    rw [hpi]
    -- Show `Complex.exp (Complex.I * ccwAngle (sub2 u v) (sub2 v' u)) = -Complex.exp (Complex.I * (polarAngle (sub2 v' u) - polarAngle (sub2 v u)))`!
    have hneg : toC (sub2 u v) = -toC (sub2 v u) := by
      apply Complex.ext <;> simp [toC, sub2]
    have hz1 : toC (sub2 v' u) / toC (sub2 u v) ≠ 0 :=
      div_ne_zero (toC_ne_zero hv'u_ne) (toC_ne_zero huv_ne)
    have hnorm1 : (‖toC (sub2 v' u) / toC (sub2 u v)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz1)
    have hccw_exp : Complex.exp (Complex.I * ccwAngle (sub2 u v) (sub2 v' u)) =
        (toC (sub2 v' u) / toC (sub2 u v)) / ‖toC (sub2 v' u) / toC (sub2 u v)‖ := by
      unfold ccwAngle
      have hmul := Complex.norm_mul_exp_arg_mul_I (toC (sub2 v' u) / toC (sub2 u v))
      rw [mul_comm (Complex.arg _ : ℂ) Complex.I] at hmul
      exact (eq_div_iff hnorm1).mpr (by rw [mul_comm, hmul])
    have hrhs_exp : Complex.exp (Complex.I * (polarAngle (sub2 v' u) - polarAngle (sub2 v u))) =
        (toC (sub2 v' u) / ‖toC (sub2 v' u)‖) / (toC (sub2 v u) / ‖toC (sub2 v u)‖) := by
      rw [mul_sub, Complex.exp_sub, exp_I_polarAngle hv'u_ne, exp_I_polarAngle hvu_ne]
    rw [hccw_exp, hrhs_exp, hneg, div_neg, norm_neg, norm_div, Complex.ofReal_div]
    have hnu : (‖toC (sub2 v u)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (toC_ne_zero hvu_ne))
    have hnv : (‖toC (sub2 v' u)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (toC_ne_zero hv'u_ne))
    have hzu : toC (sub2 v u) ≠ 0 := toC_ne_zero hvu_ne
    field_simp [hzu, hnu, hnv]
  exact eq_of_exp_I_eq (hexp_gap.trans hexp_rhs.symm) (by linarith) (by linarith)

/-- Local cyclic neighbor analysis at a vertex `u`:
- Either `u` has no incident hull edge, in which case the sum of triangle angles at `u` is `2π`;
- Or `u` has a unique incoming hull edge `v_in → u` and unique outgoing hull edge `u → v_out`,
  in which case the sum of triangle angles at `u` is `π - ccwAngle (sub2 u v_in) (sub2 v_out u)`. -/
lemma vertex_angle_sum_analysis {V : Finset P2} (hgp : InGeneralPosition V)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : MaxStraightPlanar V G) (hV : 3 ≤ V.card)
    (u : V) :
    ((∀ v : V, ¬ IsHullEdge V v u) ∧ (∀ v : V, ¬ IsHullEdge V u v) ∧
      (∑ t ∈ (emptyTriSet V G).filter (fun t => t.1 = u),
        ccwAngle (sub2 t.2.1 t.1) (sub2 t.2.2 t.1)) = 2 * Real.pi) ∨
    (∃ v_in v_out : V,
      IsHullEdge V v_in u ∧ IsHullEdge V u v_out ∧
      (∀ v : V, IsHullEdge V v u → v = v_in) ∧
      (∀ v : V, IsHullEdge V u v → v = v_out) ∧
      (∑ t ∈ (emptyTriSet V G).filter (fun t => t.1 = u),
        ccwAngle (sub2 t.2.1 t.1) (sub2 t.2.2 t.1)) =
        Real.pi - ccwAngle (sub2 u v_in) (sub2 v_out u)) := by
  classical
  let Nu : Finset V := Finset.univ.filter (fun v => G.Adj u v)
  have hd_ge2 : 2 ≤ Nu.card := vertex_deg_ge_two hgp hG hV u
  set d := Nu.card
  have hd_pos : 0 < d := by omega
  let θOf : V → ℝ := fun v => polarAngle (sub2 v u)
  have hθ_inj : Set.InjOn θOf (Nu : Set V) := by
    intro v₁ hv₁ v₂ hv₂ heq
    simp only [Finset.mem_coe, Nu, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact polarAngle_sub2_inj hgp hv₁.ne.symm hv₂.ne.symm heq
  let A : Finset ℝ := Nu.image θOf
  have hA_card : A.card = d := Finset.card_image_of_injOn hθ_inj
  let emb : Fin d ↪o ℝ := A.orderEmbOfFin hA_card
  -- For each `i : Fin d`, pick the unique `v ∈ Nu` with `θOf v = emb i`!
  have hex_v : ∀ i : Fin d, ∃ v : V, v ∈ Nu ∧ θOf v = emb i := by
    intro i
    have hmem : emb i ∈ A := Finset.orderEmbOfFin_mem A hA_card i
    exact Finset.mem_image.mp hmem
  choose f hf_mem hf_θ using hex_v
  have hf_adj : ∀ i : Fin d, G.Adj u (f i) := fun i => by
    have := hf_mem i; simp only [Nu, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
  have hf_inj : Function.Injective f := by
    intro i j heq
    apply emb.injective
    rw [← hf_θ i, ← hf_θ j, heq]
  have hf_surj : ∀ v ∈ Nu, ∃ i : Fin d, f i = v := by
    intro v hv
    have hmemA : θOf v ∈ A := Finset.mem_image_of_mem θOf hv
    have hrange : Set.range emb = (A : Set ℝ) := Finset.range_orderEmbOfFin A hA_card
    have : θOf v ∈ Set.range emb := hrange.symm ▸ hmemA
    rcases this with ⟨i, hi⟩
    exact ⟨i, hθ_inj (hf_mem i) hv ((hf_θ i).trans hi)⟩
  let nextIdx : Fin d ≃ Fin d :=
    { toFun := fun i => ⟨(i.1 + 1) % d, Nat.mod_lt _ hd_pos⟩
      invFun := fun i => ⟨(i.1 + d - 1) % d, Nat.mod_lt _ hd_pos⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp
        by_cases h : i.1 + 1 < d
        · rw [Nat.mod_eq_of_lt h]
          have : i.1 + 1 + d - 1 = i.1 + d := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        · have hi : i.1 + 1 = d := by omega
          rw [hi, Nat.mod_self, zero_add]
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      right_inv := fun i => by
        apply Fin.ext; dsimp
        by_cases h : i.1 = 0
        · have hinner : (i.1 + d - 1) % d = d - 1 := by
            rw [h, zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [hinner, show d - 1 + 1 = d by omega, Nat.mod_self, h]
        · have hinner : (i.1 + d - 1) % d = i.1 - 1 := by
            have h1 : i.1 + d - 1 = d + (i.1 - 1) := by omega
            rw [h1, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hinner, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2] }
  have hnext_ne : ∀ i : Fin d, nextIdx i ≠ i := by
    intro i heq
    have hval := congrArg Fin.val heq
    dsimp [nextIdx] at hval
    by_cases h : i.1 + 1 < d
    · rw [Nat.mod_eq_of_lt h] at hval; omega
    · have : i.1 + 1 = d := by omega
      rw [this, Nat.mod_self] at hval; omega
  have hθ_lt : ∀ i j : Fin d, i < j → θOf (f i) < θOf (f j) := by
    intro i j hij; rw [hf_θ i, hf_θ j]; exact emb.strictMono hij
  let gap : Fin d → ℝ := fun i =>
    if i.1 + 1 < d then θOf (f (nextIdx i)) - θOf (f i)
    else θOf (f (nextIdx i)) - θOf (f i) + 2 * Real.pi
  have hgap_formula : ∀ i : Fin d,
      gap i = if θOf (f i) < θOf (f (nextIdx i))
        then θOf (f (nextIdx i)) - θOf (f i)
        else θOf (f (nextIdx i)) - θOf (f i) + 2 * Real.pi := by
    intro i; dsimp [gap]
    by_cases h : i.1 + 1 < d
    · have hlt : i < nextIdx i := by
        change i.1 < (i.1 + 1) % d; rw [Nat.mod_eq_of_lt h]; omega
      have hθ := hθ_lt i (nextIdx i) hlt
      simp only [h, hθ, ↓reduceIte]
    · have hi : i.1 + 1 = d := by omega
      have hlt : nextIdx i < i := by
        change (i.1 + 1) % d < i.1; rw [hi, Nat.mod_self]; omega
      have hθ : ¬ (θOf (f i) < θOf (f (nextIdx i))) := not_lt.mpr (le_of_lt (hθ_lt (nextIdx i) i hlt))
      simp only [h, hθ, ↓reduceIte]
  -- Exact sum `∑ i : Fin d, gap i = 2π`!
  have hgap_sum : (∑ i : Fin d, gap i) = 2 * Real.pi := by
    have hsplit : ∀ i : Fin d,
        gap i = (θOf (f (nextIdx i)) - θOf (f i)) +
          (if i.1 + 1 < d then (0 : ℝ) else 2 * Real.pi) := by
      intro i; dsimp [gap]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcancel : (∑ i : Fin d, θOf (f (nextIdx i))) = ∑ i : Fin d, θOf (f i) :=
      Equiv.sum_comp nextIdx (fun i => θOf (f i))
    rw [hcancel, sub_self, zero_add]
    have hlast : (∑ i : Fin d, if i.1 + 1 < d then (0 : ℝ) else 2 * Real.pi) = 2 * Real.pi := by
      let last : Fin d := ⟨d - 1, by omega⟩
      rw [Finset.sum_eq_single last]
      · have : ¬ (last.1 + 1 < d) := by dsimp [last]; omega
        simp only [this, ↓reduceIte]
      · intro i _ hne
        have hlt : i.1 + 1 < d := by
          have : i.1 ≠ d - 1 := fun h => hne (Fin.ext h)
          omega
        simp only [hlt, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ last) h
    exact hlast
  -- Lower bound: for ANY `i, j : Fin d` with `0 < orient u (f i) (f j)`, `gap i ≤ ccwAngle (f i - u) (f j - u)`!
  have hgap_le_ccw : ∀ i j : Fin d, 0 < orient u (f i) (f j) →
      gap i ≤ ccwAngle (sub2 (f i) u) (sub2 (f j) u) := by
    intro i j hor
    have hij_ne : i ≠ j := by intro h; subst h; linarith [orient_self_right u (f i)]
    rw [ccwAngle_eq_polarAngle_sub hor]
    dsimp [gap]
    by_cases h : i.1 + 1 < d
    · simp only [h, ↓reduceIte]
      have hnext_val : (nextIdx i).1 = i.1 + 1 := Nat.mod_eq_of_lt h
      split_ifs with hlt
      · have hij : i < j := by
          rcases lt_trichotomy i j with h1 | h1 | h1
          · exact h1
          · exact absurd h1 hij_ne
          · linarith [hθ_lt j i h1]
        have hle_idx : nextIdx i ≤ j := by
          change (nextIdx i).1 ≤ j.1; rw [hnext_val]; exact hij
        have hle_θ : θOf (f (nextIdx i)) ≤ θOf (f j) := by
          rcases eq_or_lt_of_le hle_idx with rfl | hlt2
          · exact le_rfl
          · exact le_of_lt (hθ_lt _ _ hlt2)
        linarith
      · have hrange_next := polarAngle_range (sub2 (f (nextIdx i)) u)
        have hrange_j := polarAngle_range (sub2 (f j) u)
        dsimp [θOf] at *
        linarith
    · simp only [h, ↓reduceIte]
      have hi : i.1 + 1 = d := by omega
      have hnext0 : (nextIdx i).1 = 0 := by change (i.1 + 1) % d = 0; rw [hi, Nat.mod_self]
      have hji : j < i := by change j.1 < i.1; have : j.1 ≠ i.1 := fun h' => hij_ne (Fin.ext h'.symm); omega
      have hnot : ¬ (θOf (f i) < θOf (f j)) := not_lt.mpr (le_of_lt (hθ_lt j i hji))
      dsimp [θOf] at hnot
      simp only [hnot, ↓reduceIte]
      have h0le : nextIdx i ≤ j := by change (nextIdx i).1 ≤ j.1; rw [hnext0]; exact Nat.zero_le _
      have hle_θ : θOf (f (nextIdx i)) ≤ θOf (f j) := by
        rcases eq_or_lt_of_le h0le with rfl | hlt2
        · exact le_rfl
        · exact le_of_lt (hθ_lt _ _ hlt2)
      linarith
  -- Symmetric bound for `0 < orient u (f j) (f (nextIdx i))`: `gap i ≤ ccwAngle (f j - u) (f (nextIdx i) - u)`!
  have hgap_le_ccw_right : ∀ i j : Fin d, 0 < orient u (f j) (f (nextIdx i)) →
      gap i ≤ ccwAngle (sub2 (f j) u) (sub2 (f (nextIdx i)) u) := by
    intro i j hor
    have hj_ne : j ≠ nextIdx i := by intro h; subst h; linarith [orient_self_right u (f (nextIdx i))]
    rw [ccwAngle_eq_polarAngle_sub hor]
    dsimp [gap]
    by_cases h : i.1 + 1 < d
    · simp only [h, ↓reduceIte]
      have hnext_val : (nextIdx i).1 = i.1 + 1 := Nat.mod_eq_of_lt h
      split_ifs with hlt
      · have hjn : j < nextIdx i := by
          rcases lt_trichotomy j (nextIdx i) with h1 | h1 | h1
          · exact h1
          · exact absurd h1 hj_ne
          · linarith [hθ_lt (nextIdx i) j h1]
        have hle_idx : j ≤ i := by
          change j.1 ≤ i.1; have : j.1 < (nextIdx i).1 := hjn; rw [hnext_val] at this; omega
        have hle_θ : θOf (f j) ≤ θOf (f i) := by
          rcases eq_or_lt_of_le hle_idx with rfl | hlt2
          · exact le_rfl
          · exact le_of_lt (hθ_lt _ _ hlt2)
        linarith
      · have hrange_i := polarAngle_range (sub2 (f i) u)
        have hrange_j := polarAngle_range (sub2 (f j) u)
        dsimp [θOf] at *
        linarith
    · simp only [h, ↓reduceIte]
      have hi : i.1 + 1 = d := by omega
      have hnext0 : (nextIdx i).1 = 0 := by change (i.1 + 1) % d = 0; rw [hi, Nat.mod_self]
      have h0j : nextIdx i < j := by
        change (nextIdx i).1 < j.1; rw [hnext0]
        have : j.1 ≠ 0 := fun h' => hj_ne (Fin.ext (h'.trans hnext0.symm))
        omega
      have hnot : ¬ (θOf (f j) < θOf (f (nextIdx i))) := not_lt.mpr (le_of_lt (hθ_lt (nextIdx i) j h0j))
      dsimp [θOf] at hnot
      simp only [hnot, ↓reduceIte]
      have hji : j ≤ i := by change j.1 ≤ i.1; omega
      have hle_θ : θOf (f j) ≤ θOf (f i) := by
        rcases eq_or_lt_of_le hji with rfl | hlt2
        · exact le_rfl
        · exact le_of_lt (hθ_lt _ _ hlt2)
      linarith
  -- Every `i : Fin d` has `gap i > 0`!
  have hgap_pos : ∀ i : Fin d, 0 < gap i := by
    intro i; dsimp [gap]; split_ifs with h
    · have hlt : i < nextIdx i := by change i.1 < (i.1 + 1) % d; rw [Nat.mod_eq_of_lt h]; omega
      linarith [hθ_lt i (nextIdx i) hlt]
    · have h1 := polarAngle_range (sub2 (f (nextIdx i)) u)
      have h2 := polarAngle_range (sub2 (f i) u)
      dsimp [θOf] at *; linarith
  -- Classify each `i : Fin d`: either `0 < orient u (f i) (f (nextIdx i))` (gives triangle & `gap i < π`),
  -- or `orient u (f i) (f (nextIdx i)) < 0` (gives BOTH hull edges `f i → u` and `u → f (nextIdx i)` & `gap i > π`)!
  have hclass : ∀ i : Fin d,
      (0 < orient u (f i) (f (nextIdx i)) ∧
        (u, f i, f (nextIdx i)) ∈ emptyTriSet V G ∧
        gap i = ccwAngle (sub2 (f i) u) (sub2 (f (nextIdx i)) u) ∧
        gap i < Real.pi) ∨
      (orient u (f i) (f (nextIdx i)) < 0 ∧
        IsHullEdge V (f i) u ∧ IsHullEdge V u (f (nextIdx i)) ∧
        gap i = Real.pi + ccwAngle (sub2 u (f i)) (sub2 (f (nextIdx i)) u) ∧
        Real.pi < gap i) := by
    intro i
    have hor_ne : orient u (f i) (f (nextIdx i)) ≠ 0 :=
      hgp u u.2 (f i) (f i).2 (f (nextIdx i)) (f (nextIdx i)).2
        (Subtype.coe_ne_coe.mpr (hf_adj i).ne)
        (Subtype.coe_ne_coe.mpr (fun h => hnext_ne i (hf_inj h.symm)))
        (Subtype.coe_ne_coe.mpr (hf_adj (nextIdx i)).ne)
    rcases lt_or_gt_of_ne hor_ne with hlt | hgt
    · right
      have hgap_eq : gap i = Real.pi + ccwAngle (sub2 u (f i)) (sub2 (f (nextIdx i)) u) := by
        rw [hgap_formula i]; exact reflex_gap_eq_pi_add_ext hlt
      have hext_pos : 0 < cross2 (sub2 u (f i)) (sub2 (f (nextIdx i)) u) := by
        have : cross2 (sub2 u (f i)) (sub2 (f (nextIdx i)) u) = -orient u (f i) (f (nextIdx i)) := by
          unfold orient cross2 sub2; ring
        linarith
      have hgap_gt : Real.pi < gap i := by linarith [(ccwAngle_pos_lt_pi hext_pos).1]
      -- `IsHullEdge V (f i) u`: no vertex `w` has `0 < orient u (f i) w`!
      have hhin : IsHullEdge V (f i) u := by
        refine ⟨(hf_adj i).ne.symm, ?_⟩
        intro w hwf hwu
        have hne0 := hgp u u.2 (f i) (f i).2 w w.2 (Subtype.coe_ne_coe.mpr (hf_adj i).ne)
          (Subtype.coe_ne_coe.mpr hwf.symm) (Subtype.coe_ne_coe.mpr hwu.symm)
        have hnot_pos : ¬ (0 < orient u (f i) w) := by
          intro hpos
          obtain ⟨z, hz_adj, hzo⟩ := left_neighbor_exists hgp hG ⟨w, hpos⟩
          obtain ⟨j, rfl⟩ := hf_surj z (by simp [Nu, hz_adj])
          have hle := hgap_le_ccw i j hzo
          linarith [(ccwAngle_pos_lt_pi hzo).2]
        have hlt_w : orient u (f i) w < 0 := lt_of_le_of_ne (le_of_not_gt hnot_pos) hne0
        have : orient (f i) u w = -orient u (f i) w := by unfold orient cross2 sub2; ring
        linarith
      -- `IsHullEdge V u (f (nextIdx i))`: no vertex `w` has `orient u (f (nextIdx i)) w < 0`!
      have hhout : IsHullEdge V u (f (nextIdx i)) := by
        refine ⟨(hf_adj (nextIdx i)).ne, ?_⟩
        intro w hwu hwf
        have hne0 := hgp u u.2 (f (nextIdx i)) (f (nextIdx i)).2 w w.2
          (Subtype.coe_ne_coe.mpr (hf_adj (nextIdx i)).ne)
          (Subtype.coe_ne_coe.mpr hwf.symm) (Subtype.coe_ne_coe.mpr hwu.symm)
        have hnot_neg : ¬ (orient u (f (nextIdx i)) w < 0) := by
          intro hneg
          obtain ⟨z, hz_adj, hzo⟩ := right_neighbor_exists hgp hG ⟨w, hneg⟩
          obtain ⟨j, rfl⟩ := hf_surj z (by simp [Nu, hz_adj])
          have hzo' : 0 < orient u (f j) (f (nextIdx i)) := by rw [orient_swap]; linarith
          have hle := hgap_le_ccw_right i j hzo'
          linarith [(ccwAngle_pos_lt_pi hzo').2]
        exact lt_of_le_of_ne (le_of_not_gt hnot_neg) hne0.symm
      exact ⟨hlt, hhin, hhout, hgap_eq, hgap_gt⟩
    · left
      have hgap_eq : gap i = ccwAngle (sub2 (f i) u) (sub2 (f (nextIdx i)) u) := by
        rw [hgap_formula i, ccwAngle_eq_polarAngle_sub hgt]
      have hgap_lt : gap i < Real.pi := by rw [hgap_eq]; exact (ccwAngle_pos_lt_pi hgt).2
      -- Show `(u, f i, f (nextIdx i)) ∈ emptyTriSet V G`!
      obtain ⟨w, hw_pos, huw, hvw, hempty, hw_min⟩ :=
        left_triangle_exists hgp hG (hf_adj i) ⟨f (nextIdx i), hgt⟩
      obtain ⟨j, rfl⟩ := hf_surj w (by simp [Nu, huw])
      have hle1 : ccwAngle (sub2 (f i) u) (sub2 (f j) u) ≤ gap i := by
        rw [hgap_eq]; exact hw_min (f (nextIdx i)) (hf_adj (nextIdx i)) hgt
      have hle2 : gap i ≤ ccwAngle (sub2 (f i) u) (sub2 (f j) u) := hgap_le_ccw i j hw_pos
      have heq_ang : ccwAngle (sub2 (f i) u) (sub2 (f j) u) =
          ccwAngle (sub2 (f i) u) (sub2 (f (nextIdx i)) u) := by linarith
      have hj_eq : f j = f (nextIdx i) := by
        -- From `ccwAngle (f i - u) (f j - u) = ccwAngle (f i - u) (f (nextIdx i) - u)`,
        -- `exp(I * polarAngle(f j - u)) = exp(I * polarAngle(f (nextIdx i) - u))`, so `θOf (f j) = θOf (f (nextIdx i))`!
        have h1 : sub2 (f i) u ≠ (0, 0) := cross2_ne_zero_left (ne_of_gt hgt)
        have h2 : sub2 (f j) u ≠ (0, 0) := cross2_ne_zero_right (ne_of_gt hw_pos)
        have h3 : sub2 (f (nextIdx i)) u ≠ (0, 0) := cross2_ne_zero_right (ne_of_gt hgt)
        have hexp_eq : Complex.exp (Complex.I * (polarAngle (sub2 (f j) u) - polarAngle (sub2 (f i) u))) =
            Complex.exp (Complex.I * (polarAngle (sub2 (f (nextIdx i)) u) - polarAngle (sub2 (f i) u))) := by
          rw [← exp_I_arg_div h1 h2, ← exp_I_arg_div h1 h3, heq_ang]
        have hexp_θ : Complex.exp (Complex.I * ↑(θOf (f j))) =
            Complex.exp (Complex.I * ↑(θOf (f (nextIdx i)))) := by
          have hmul := congrArg (· * Complex.exp (Complex.I * ↑(θOf (f i)))) hexp_eq
          dsimp [θOf] at hmul ⊢
          rw [← Complex.exp_add, ← Complex.exp_add] at hmul
          have hsimp1 : Complex.I * (↑(polarAngle (sub2 (f j) u)) - ↑(polarAngle (sub2 (f i) u))) +
              Complex.I * ↑(polarAngle (sub2 (f i) u)) = Complex.I * ↑(polarAngle (sub2 (f j) u)) := by ring
          have hsimp2 : Complex.I * (↑(polarAngle (sub2 (f (nextIdx i)) u)) - ↑(polarAngle (sub2 (f i) u))) +
              Complex.I * ↑(polarAngle (sub2 (f i) u)) = Complex.I * ↑(polarAngle (sub2 (f (nextIdx i)) u)) := by ring
          rwa [hsimp1, hsimp2] at hmul
        have hθ_eq : θOf (f j) = θOf (f (nextIdx i)) := eq_of_exp_I_eq hexp_θ
          (by linarith [polarAngle_range (sub2 (f j) u), polarAngle_range (sub2 (f (nextIdx i)) u)])
          (by linarith [polarAngle_range (sub2 (f j) u), polarAngle_range (sub2 (f (nextIdx i)) u)])
        exact hθ_inj (hf_mem j) (hf_mem (nextIdx i)) hθ_eq
      have hmem_tri : (u, f i, f (nextIdx i)) ∈ emptyTriSet V G := by
        rw [← hj_eq]
        simp only [emptyTriSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨hw_pos, hf_adj i, hvw, huw.symm, hempty⟩
      exact ⟨hgt, hmem_tri, hgap_eq, hgap_lt⟩
  -- Bijection between `{i : Fin d | 0 < orient u (f i) (f (nextIdx i))}` and `(emptyTriSet V G).filter (fun t => t.1 = u)`!
  let I_pos : Finset (Fin d) := Finset.univ.filter (fun i => 0 < orient u (f i) (f (nextIdx i)))
  have hsum_tri : (∑ t ∈ (emptyTriSet V G).filter (fun t => t.1 = u),
      ccwAngle (sub2 t.2.1 t.1) (sub2 t.2.2 t.1)) = ∑ i ∈ I_pos, gap i := by
    symm
    refine Finset.sum_bij (fun i _ => (u, f i, f (nextIdx i))) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [I_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hclass i with ⟨_, hmem, _, _⟩ | ⟨hlt, _⟩
      · exact Finset.mem_filter.mpr ⟨hmem, rfl⟩
      · linarith
    · intro i₁ _ i₂ _ heq
      have h1 : f i₁ = f i₂ := congrArg (fun t => t.2.1) heq
      exact hf_inj h1
    · intro t ht
      simp only [Finset.mem_filter, emptyTriSet, Finset.mem_product, Finset.mem_univ, true_and] at ht
      rcases t with ⟨t1, t2, t3⟩
      rcases ht with ⟨⟨hor, ha1, ha2, ha3, hempty⟩, ht1⟩
      dsimp at ht1; subst ht1
      obtain ⟨i, hi_eq⟩ := hf_surj t2 (by simp [Nu, ha1])
      subst hi_eq
      rcases hclass i with ⟨hgt, hmem, _, _⟩ | ⟨_, hhin, _, _, _⟩
      · simp only [emptyTriSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hmem
        have ht3_eq : t3 = f (nextIdx i) :=
          empty_left_triangle_unique hgp hG.toStraightPlanar hor ha3.symm ha2 hempty
            hmem.1 hmem.2.2.2.1.symm hmem.2.2.1 hmem.2.2.2.2
        refine ⟨i, by simp [I_pos, hgt], ?_⟩
        rw [ht3_eq]
      · exfalso
        have hne1 : t3 ≠ f i := ha2.ne.symm
        have hne2 : t3 ≠ t1 := ha3.ne
        have hpos := hhin.2 t3 hne1 hne2
        have : orient (f i) t1 t3 = -orient t1 (f i) t3 := by unfold orient cross2 sub2; ring
        linarith
    · intro i hi
      simp only [I_pos, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hclass i with ⟨_, _, hgeq, _⟩ | ⟨hlt, _⟩
      · exact hgeq
      · linarith
  -- At most ONE `i : Fin d` has `orient u (f i) (f (nextIdx i)) < 0` (since `gap i > π` and `∑ gap = 2π`)!
  by_cases hex_neg : ∃ i₀ : Fin d, orient u (f i₀) (f (nextIdx i₀)) < 0
  · right
    obtain ⟨i₀, hi₀⟩ := hex_neg
    have hi₀_uniq : ∀ i : Fin d, orient u (f i) (f (nextIdx i)) < 0 → i = i₀ := by
      intro i hi
      by_contra hne
      have hgt_i : Real.pi < gap i := by
        rcases hclass i with ⟨hpos, _⟩ | ⟨_, _, _, _, hgt⟩; linarith; exact hgt
      have hgt_i0 : Real.pi < gap i₀ := by
        rcases hclass i₀ with ⟨hpos, _⟩ | ⟨_, _, _, _, hgt⟩; linarith; exact hgt
      have hle : gap i + gap i₀ ≤ ∑ j : Fin d, gap j := by
        have hsub : ({i, i₀} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => le_of_lt (hgap_pos j))
        rwa [Finset.sum_pair hne] at hsum_le
      linarith
    rcases hclass i₀ with ⟨hpos, _⟩ | ⟨_, hhin, hhout, hgap_i0, _⟩
    · linarith
    · refine ⟨f i₀, f (nextIdx i₀), hhin, hhout, ?_, ?_, ?_⟩
      · intro v hv
        have huv : G.Adj u v := (hull_edge_adj hG hv).symm
        obtain ⟨j, rfl⟩ := hf_surj v (by simp [Nu, huv])
        have hneg : orient u (f j) (f (nextIdx j)) < 0 := by
          have hne1 : f (nextIdx j) ≠ f j := fun h => hnext_ne j (hf_inj h)
          have hne2 : f (nextIdx j) ≠ u := (hf_adj (nextIdx j)).ne.symm
          have hpos := hv.2 (f (nextIdx j)) hne1 hne2
          have : orient (f j) u (f (nextIdx j)) = -orient u (f j) (f (nextIdx j)) := by
            unfold orient cross2 sub2; ring
          linarith
        rw [hi₀_uniq j hneg]
      · intro v hv
        have huv : G.Adj u v := hull_edge_adj hG hv
        obtain ⟨j, rfl⟩ := hf_surj v (by simp [Nu, huv])
        let k := nextIdx.symm j
        have hfk : f (nextIdx k) = f j := by simp [k]
        have hneg : orient u (f k) (f (nextIdx k)) < 0 := by
          have hne1 : f k ≠ u := (hf_adj k).ne.symm
          have hne2 : f k ≠ f j := by
            intro h; have hk : k = j := hf_inj h
            have hstep : nextIdx k = j := Equiv.apply_symm_apply nextIdx j
            rw [hk] at hstep
            exact hnext_ne j hstep
          have hpos := hv.2 (f k) hne1 hne2
          rw [hfk, orient_swap]; linarith
        have hk_eq : k = i₀ := hi₀_uniq k hneg
        rw [← hfk, hk_eq]
      · rw [hsum_tri]
        have hI_eq : I_pos = Finset.univ.erase i₀ := by
          ext i; simp only [I_pos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · intro hpos; exact ⟨fun h => by subst h; linarith, trivial⟩
          · rintro ⟨hne, _⟩
            rcases hclass i with ⟨hpos, _⟩ | ⟨hneg, _⟩
            · exact hpos
            · exact absurd (hi₀_uniq i hneg) hne
        rw [hI_eq]
        have hadd := Finset.add_sum_erase Finset.univ gap (Finset.mem_univ i₀)
        linarith
  · left
    push Not at hex_neg
    have hall_pos : ∀ i : Fin d, 0 < orient u (f i) (f (nextIdx i)) := by
      intro i
      rcases hclass i with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · exact hpos
      · linarith [hex_neg i]
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      have huv : G.Adj u v := (hull_edge_adj hG hv).symm
      obtain ⟨j, rfl⟩ := hf_surj v (by simp [Nu, huv])
      have hpos := hv.2 (f (nextIdx j)) (fun h => hnext_ne j (hf_inj h)) (hf_adj (nextIdx j)).ne.symm
      have : orient (f j) u (f (nextIdx j)) = -orient u (f j) (f (nextIdx j)) := by
        unfold orient cross2 sub2; ring
      linarith [hall_pos j]
    · intro v hv
      have huv : G.Adj u v := hull_edge_adj hG hv
      obtain ⟨j, rfl⟩ := hf_surj v (by simp [Nu, huv])
      let k := nextIdx.symm j
      have hfk : f (nextIdx k) = f j := by simp [k]
      have hne2 : f k ≠ f j := by
        intro h; have hk : k = j := hf_inj h
        have hstep : nextIdx k = j := Equiv.apply_symm_apply nextIdx j
        rw [hk] at hstep
        exact hnext_ne j hstep
      have hpos := hv.2 (f k) (hf_adj k).ne.symm hne2
      have := hall_pos k
      rw [hfk, orient_swap] at this; linarith
    · rw [hsum_tri]
      have hI_eq : I_pos = Finset.univ := by
        ext i; simp [I_pos, hall_pos i]
      rw [hI_eq, hgap_sum]

/-- Convex hull vertex set of `V` (vertices with an outgoing hull edge). -/
noncomputable def hullVerts (V : Finset P2) : Finset V :=
  @Finset.filter V (fun u => ∃ v : V, IsHullEdge V u v) (Classical.decPred _) Finset.univ

/-- Lexicographic `(y, x)` order comparison on `P2`. -/
def lexYX (a b : P2) : Prop := a.2 < b.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)

/-- Convex hull exterior angle sum theorem & single-cycle characterization:
for `3 ≤ V.card` in general position and `MaxStraightPlanar V G`,
- `3 ≤ (hullVerts V).card`,
- every `u ∈ hullVerts V` has a unique incoming hull edge `hullPrev u → u` and outgoing `u → hullNext u`,
- `hullNext` is a single cycle on `hullVerts V`, and
- `∑ u ∈ hullVerts V, ccwAngle (sub2 u (hullPrev u)) (sub2 (hullNext u) u) = 2 * Real.pi`. -/
lemma hull_cycle_and_angle_sum {V : Finset P2} (hgp : InGeneralPosition V)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : MaxStraightPlanar V G) (hV : 3 ≤ V.card) :
    3 ≤ (hullVerts V).card ∧
    ∃ (hNext hPrev : V → V),
      (∀ u ∈ hullVerts V, hNext u ∈ hullVerts V ∧ hPrev u ∈ hullVerts V ∧
        hPrev (hNext u) = u ∧ hNext (hPrev u) = u ∧
        IsHullEdge V u (hNext u) ∧ IsHullEdge V (hPrev u) u ∧
        (∀ v : V, IsHullEdge V u v → v = hNext u) ∧
        (∀ v : V, IsHullEdge V v u → v = hPrev u)) ∧
      (∀ u₁ ∈ hullVerts V, ∀ u₂ ∈ hullVerts V, ∃ k : ℕ, hNext^[k] u₁ = u₂) ∧
      (∑ u ∈ hullVerts V, ccwAngle (sub2 u (hPrev u)) (sub2 (hNext u) u)) = 2 * Real.pi := by
  classical
  -- Step 1: Unique lexicographic `(y, x)`-minimum `u₀ : V`!
  have hV_ne : (Finset.univ : Finset V).Nonempty := by
    have : 0 < Fintype.card V := by rw [Fintype.card_coe]; omega
    exact Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp this)
  obtain ⟨ymin_v, _, hymin⟩ := Finset.exists_min_image (Finset.univ : Finset V) (fun v => v.1.2) hV_ne
  let Ymin : Finset V := Finset.univ.filter (fun v => v.1.2 = ymin_v.1.2)
  have hYmin_ne : Ymin.Nonempty := ⟨ymin_v, by simp [Ymin]⟩
  obtain ⟨u₀, hu₀Y, hu₀_xmin⟩ := Finset.exists_min_image Ymin (fun v => v.1.1) hYmin_ne
  have hu₀_lex : ∀ w : V, w ≠ u₀ → u₀.1.2 < w.1.2 ∨ (w.1.2 = u₀.1.2 ∧ u₀.1.1 < w.1.1) := by
    intro w hwu
    have hy_u0 : u₀.1.2 = ymin_v.1.2 := (Finset.mem_filter.mp hu₀Y).2
    have hle : u₀.1.2 ≤ w.1.2 := hy_u0 ▸ hymin w (Finset.mem_univ w)
    rcases eq_or_lt_of_le hle with heq | hlt
    · right
      refine ⟨heq.symm, ?_⟩
      have hwY : w ∈ Ymin := by simp [Ymin, heq.symm, hy_u0]
      have hxle : u₀.1.1 ≤ w.1.1 := hu₀_xmin w hwY
      exact lt_of_le_of_ne hxle (fun hxeq => hwu (Subtype.ext (Prod.ext hxeq.symm heq.symm)))
    · exact Or.inl hlt
  -- Step 2: `u₀ ∈ hullVerts V` (pick `v₁ ≠ u₀` minimizing `polarAngle (sub2 v u₀)` — every other `w` has `0 < orient u₀ v₁ w`)!
  have hu₀_hull : u₀ ∈ hullVerts V := by
    let others : Finset V := Finset.univ.erase u₀
    have hoth_ne : others.Nonempty := by
      have : 1 < Fintype.card V := by rw [Fintype.card_coe]; omega
      have hcard : 0 < others.card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ]; omega
      exact Finset.card_pos.mp hcard
    obtain ⟨v₁, hv₁_mem, hv₁_min⟩ :=
      Finset.exists_min_image others (fun v => polarAngle (sub2 v u₀)) hoth_ne
    have hv₁_ne : v₁ ≠ u₀ := (Finset.mem_erase.mp hv₁_mem).1
    have hθ_lt_pi : ∀ w : V, w ≠ u₀ → polarAngle (sub2 w u₀) < Real.pi := by
      intro w hwu
      have hlex := hu₀_lex w hwu
      unfold polarAngle
      have him_nn : 0 ≤ (toC (sub2 w u₀)).im := by
        simp only [toC_im, sub2]; rcases hlex with h | ⟨h, _⟩ <;> linarith
      have harg_nn : 0 ≤ Complex.arg (toC (sub2 w u₀)) := Complex.arg_nonneg_iff.mpr him_nn
      change (if 0 ≤ Complex.arg (toC (sub2 w u₀)) then Complex.arg (toC (sub2 w u₀))
        else Complex.arg (toC (sub2 w u₀)) + 2 * Real.pi) < Real.pi
      simp only [harg_nn, ↓reduceIte]
      have hle := Complex.arg_le_pi (toC (sub2 w u₀))
      refine lt_of_le_of_ne hle ?_
      intro hpi
      have hne_sub : sub2 w u₀ ≠ (0, 0) := fun h => hwu (Subtype.ext (by
        unfold sub2 at h
        exact Prod.ext (by linarith [congrArg Prod.fst h]) (by linarith [congrArg Prod.snd h])))
      have hne0 : toC (sub2 w u₀) ≠ 0 := toC_ne_zero hne_sub
      have hnorm_pos : 0 < ‖toC (sub2 w u₀)‖ := norm_pos_iff.mpr hne0
      have him0 : (toC (sub2 w u₀)).im = 0 := by
        have hsin := Complex.sin_arg (toC (sub2 w u₀))
        rw [hpi, Real.sin_pi] at hsin
        exact (div_eq_zero_iff.mp hsin.symm).resolve_right (ne_of_gt hnorm_pos)
      have hre_neg : (toC (sub2 w u₀)).re < 0 := by
        have hcos := Complex.cos_arg hne0
        rw [hpi, Real.cos_pi] at hcos
        have hmul := (div_eq_iff (ne_of_gt hnorm_pos)).mp hcos.symm
        linarith
      simp only [toC_im, toC_re, sub2] at him0 hre_neg
      rcases hlex with h | ⟨_, h⟩ <;> linarith
    have hhull_u0v1 : IsHullEdge V u₀ v₁ := by
      refine ⟨hv₁_ne.symm, ?_⟩
      intro w hwu hwv
      have hne0 := hgp u₀ u₀.2 v₁ v₁.2 w w.2 (Subtype.coe_ne_coe.mpr hv₁_ne.symm)
        (Subtype.coe_ne_coe.mpr hwv.symm) (Subtype.coe_ne_coe.mpr hwu.symm)
      have hle_θ : polarAngle (sub2 v₁ u₀) ≤ polarAngle (sub2 w u₀) :=
        hv₁_min w (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩)
      have hlt_θ : polarAngle (sub2 v₁ u₀) < polarAngle (sub2 w u₀) :=
        lt_of_le_of_ne hle_θ (fun heq => hwv (polarAngle_sub2_inj hgp hv₁_ne hwu heq).symm)
      -- Both `polarAngle (v₁ - u₀)` and `polarAngle (w - u₀)` lie in `[0, π)` with `θ(v₁) < θ(w)`,
      -- so `orient u₀ v₁ w > 0`!
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · exfalso
        have hswap : 0 < cross2 (sub2 w u₀) (sub2 v₁ u₀) := by
          change 0 < orient u₀ w v₁; rw [orient_swap]; linarith
        have hccw := ccwAngle_eq_polarAngle_sub hswap
        have hnot : ¬ (polarAngle (sub2 w u₀) < polarAngle (sub2 v₁ u₀)) := not_lt.mpr (le_of_lt hlt_θ)
        simp only [hnot, ↓reduceIte] at hccw
        have hlt_pi := (ccwAngle_pos_lt_pi hswap).2
        have h1 := hθ_lt_pi w hwu
        have h2 := polarAngle_range (sub2 v₁ u₀)
        linarith
      · exact hpos
    simp only [hullVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v₁, hhull_u0v1⟩
  -- Step 3: Define `hNext` and `hPrev` on `hullVerts V` from `vertex_angle_sum_analysis`!
  have hex_np : ∀ u : V, u ∈ hullVerts V →
      ∃ v_in v_out : V, IsHullEdge V v_in u ∧ IsHullEdge V u v_out ∧
        (∀ v : V, IsHullEdge V v u → v = v_in) ∧ (∀ v : V, IsHullEdge V u v → v = v_out) := by
    intro u hu
    simp only [hullVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rcases hu with ⟨v₀, hv₀⟩
    rcases vertex_angle_sum_analysis hgp hG hV u with ⟨_, hno, _⟩ | ⟨vi, vo, h1, h2, h3, h4, _⟩
    · exact absurd hv₀ (hno v₀)
    · exact ⟨vi, vo, h1, h2, h3, h4⟩
  let hNext : V → V := fun u =>
    if h : u ∈ hullVerts V then (hex_np u h).choose_spec.choose else u
  let hPrev : V → V := fun u =>
    if h : u ∈ hullVerts V then (hex_np u h).choose else u
  have hNP_spec : ∀ u ∈ hullVerts V,
      IsHullEdge V (hPrev u) u ∧ IsHullEdge V u (hNext u) ∧
      (∀ v : V, IsHullEdge V v u → v = hPrev u) ∧
      (∀ v : V, IsHullEdge V u v → v = hNext u) := by
    intro u hu
    dsimp [hNext, hPrev]
    simp only [hu, ↓reduceDIte]
    exact (hex_np u hu).choose_spec.choose_spec
  -- Closure & inverse properties on `hullVerts V`:
  have hNext_mem : ∀ u ∈ hullVerts V, hNext u ∈ hullVerts V := by
    intro u hu
    have he : IsHullEdge V u (hNext u) := (hNP_spec u hu).2.1
    rcases vertex_angle_sum_analysis hgp hG hV (hNext u) with ⟨hno, _, _⟩ | ⟨_, vo, _, h2, _, _, _⟩
    · exact absurd he (hno u)
    · simp only [hullVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨vo, h2⟩
  have hPrev_mem : ∀ u ∈ hullVerts V, hPrev u ∈ hullVerts V := by
    intro u hu
    simp only [hullVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨u, (hNP_spec u hu).1⟩
  have hPrev_Next : ∀ u ∈ hullVerts V, hPrev (hNext u) = u := fun u hu =>
    ((hNP_spec (hNext u) (hNext_mem u hu)).2.2.1 u (hNP_spec u hu).2.1).symm
  have hNext_Prev : ∀ u ∈ hullVerts V, hNext (hPrev u) = u := fun u hu =>
    ((hNP_spec (hPrev u) (hPrev_mem u hu)).2.2.2 u (hNP_spec u hu).1).symm
  -- Step 4: `3 ≤ (hullVerts V).card`!
  have hH_card3 : 3 ≤ (hullVerts V).card := by
    let u₁ := hNext u₀
    let u₂ := hNext u₁
    have hu₁H : u₁ ∈ hullVerts V := hNext_mem u₀ hu₀_hull
    have hu₂H : u₂ ∈ hullVerts V := hNext_mem u₁ hu₁H
    have h01 : u₀ ≠ u₁ := (hNP_spec u₀ hu₀_hull).2.1.1
    have h12 : u₁ ≠ u₂ := (hNP_spec u₁ hu₁H).2.1.1
    have h02 : u₀ ≠ u₂ := by
      intro heq
      -- Pick a third vertex `w ∉ {u₀, u₁}` (exists since `3 ≤ V.card`):
      have hex_w : ∃ w : V, w ≠ u₀ ∧ w ≠ u₁ := by
        by_contra h; push Not at h
        have hle : Fintype.card V ≤ 2 := by
          have : (Finset.univ : Finset V) ⊆ {u₀, u₁} := by
            intro x _; simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases hx : x = u₀; exact Or.inl hx; exact Or.inr (h x hx)
          have := le_trans (Finset.card_le_card this) Finset.card_le_two
          simpa using this
        rw [Fintype.card_coe] at hle; omega
      obtain ⟨w, hw0, hw1⟩ := hex_w
      have hw2 : w ≠ hNext u₁ := by change w ≠ u₂; exact heq ▸ hw0
      have h1 := (hNP_spec u₀ hu₀_hull).2.1.2 w hw0 hw1
      have h2 := (hNP_spec u₁ hu₁H).2.1.2 w hw1 hw2
      have hnext_u1 : hNext u₁ = u₀ := heq.symm
      rw [hnext_u1] at h2
      have hnext_u0 : hNext u₀ = u₁ := rfl
      rw [hnext_u0] at h1
      have : orient u₁ u₀ w = -orient u₀ u₁ w := by unfold orient cross2 sub2; ring
      linarith
    have hsub : ({u₀, u₁, u₂} : Finset V) ⊆ hullVerts V := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl; exact hu₀_hull; exact hu₁H; exact hu₂H
    have hcard_3 : ({u₀, u₁, u₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
      simp [h01, h02]
    linarith [Finset.card_le_card hsub]
  -- Step 5: Unique wrap lemma — for `u ∈ hullVerts V`, `¬(polarAngle(u - hPrev u) < polarAngle(hNext u - u)) → u = u₀`!
  have hwrap_only_u0 : ∀ u ∈ hullVerts V,
      ¬ (polarAngle (sub2 u (hPrev u)) < polarAngle (sub2 (hNext u) u)) → u = u₀ := by
    intro u hu hnotlt
    have hcross : 0 < cross2 (sub2 u (hPrev u)) (sub2 (hNext u) u) := by
      have h1 := (hNP_spec u hu).1.2 (hNext u)
        (by
          intro heq
          have hex_w : ∃ w : V, w ≠ u ∧ w ≠ hNext u := by
            by_contra h; push Not at h
            have hle : Fintype.card V ≤ 2 := by
              have : (Finset.univ : Finset V) ⊆ {u, hNext u} := by
                intro x _; simp only [Finset.mem_insert, Finset.mem_singleton]
                by_cases hx : x = u; exact Or.inl hx; exact Or.inr (h x hx)
              have := le_trans (Finset.card_le_card this) Finset.card_le_two; simpa using this
            rw [Fintype.card_coe] at hle; omega
          obtain ⟨w, hwu, hwn⟩ := hex_w
          have ha := (hNP_spec u hu).1.2 w (heq ▸ hwn) hwu
          have hb := (hNP_spec u hu).2.1.2 w hwu hwn
          rw [← heq] at ha
          have : orient (hNext u) u w = -orient u (hNext u) w := by unfold orient cross2 sub2; ring
          linarith)
        (hNP_spec u hu).2.1.1.symm
      have : cross2 (sub2 u (hPrev u)) (sub2 (hNext u) u) = orient (hPrev u) u (hNext u) := by
        unfold orient cross2 sub2; ring
      linarith
    have hwrap : (sub2 u (hPrev u)).2 < 0 ∧ 0 ≤ (sub2 (hNext u) u).2 := by
      by_contra hnw
      exact hnotlt (polarAngle_lt_of_cross_pos hcross hnw)
    -- By Cramer's rule, EVERY `w : V` has `u.2 < w.2 ∨ (w.2 = u.2 ∧ u.1 ≤ w.1)`, hence `u = u₀`!
    by_contra hne_u0
    have hlex_u := hu₀_lex u hne_u0
    -- Apply Cramer's rule to `e₁ = sub2 u (hPrev u)`, `e₂ = sub2 (hNext u) u`, `d = sub2 u₀ u`!
    set e₁ := sub2 u (hPrev u)
    set e₂ := sub2 (hNext u) u
    set dv := sub2 u₀ u
    have hce1 : 0 ≤ cross2 e₁ dv := by
      have hid : cross2 e₁ dv = orient (hPrev u) u u₀ := by dsimp [e₁, dv]; unfold orient cross2 sub2; ring
      rw [hid]
      by_cases h1 : u₀ = hPrev u
      · rw [h1, orient_self_ends]
      · exact le_of_lt ((hNP_spec u hu).1.2 u₀ h1 (Ne.symm hne_u0))
    have hce2 : 0 ≤ cross2 e₂ dv := by
      have hid : cross2 e₂ dv = orient u (hNext u) u₀ := by dsimp [e₂, dv]; unfold orient cross2 sub2; ring
      rw [hid]
      by_cases h1 : u₀ = hNext u
      · rw [h1, orient_self_right]
      · exact le_of_lt ((hNP_spec u hu).2.1.2 u₀ (Ne.symm hne_u0) h1)
    have hcr := cramer2 e₁ e₂ dv
    have hcr2 : cross2 e₁ e₂ * dv.2 = (-cross2 e₂ dv) * e₁.2 + cross2 e₁ dv * e₂.2 := by
      have hsw : cross2 dv e₂ = -cross2 e₂ dv := by unfold cross2; ring
      linear_combination hcr.2 + e₁.2 * hsw
    have hdv2_nn : 0 ≤ dv.2 := by nlinarith [hwrap.1, hwrap.2]
    have hdv2_eq : dv.2 = 0 := by
      dsimp [dv, sub2] at hdv2_nn ⊢
      rcases hlex_u with h | ⟨h, _⟩ <;> linarith
    have hdv1_neg : dv.1 < 0 := by
      dsimp [dv, sub2] at hdv2_eq ⊢
      rcases hlex_u with h | ⟨_, h⟩ <;> linarith
    -- With `dv.2 = 0`, `cross2 e₁ dv = -e₁.2 * dv.1 < 0` since `e₁.2 < 0` and `dv.1 < 0` — CONTRADICTION!
    have hce1_neg : cross2 e₁ dv < 0 := by
      have : cross2 e₁ dv = e₁.1 * dv.2 - e₁.2 * dv.1 := rfl
      rw [this, hdv2_eq]; nlinarith [hwrap.1]
    linarith
  -- Step 6: Prove `hNext` is a SINGLE cycle on `hullVerts V` (every orbit hits `u₀`)!
  have hsingle_cycle : ∀ u₁ ∈ hullVerts V, ∀ u₂ ∈ hullVerts V, ∃ k : ℕ, hNext^[k] u₁ = u₂ := by
    -- First show EVERY `u ∈ hullVerts V` reaches `u₀`:
    have hreach_u0 : ∀ u ∈ hullVerts V, ∃ k : ℕ, hNext^[k] u = u₀ := by
      intro u hu
      have hiter_mem : ∀ k : ℕ, hNext^[k] u ∈ hullVerts V := by
        intro k; induction k with
        | zero => exact hu
        | succ k ih => rw [Function.iterate_succ_apply']; exact hNext_mem _ ih
      -- Orbit `{hNext^[k] u | k ≤ (hullVerts V).card}` is nonempty; pick `x` in it maximizing `polarAngle (hNext x - x)`!
      let orb : Finset V := (Finset.range ((hullVerts V).card + 1)).image (fun k => hNext^[k] u)
      have horb_ne : orb.Nonempty := ⟨u, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
      obtain ⟨x, hx_orb, hx_max⟩ :=
        Finset.exists_max_image orb (fun z => polarAngle (sub2 (hNext z) z)) horb_ne
      rcases Finset.mem_image.mp hx_orb with ⟨k, hk_lt, rfl⟩
      -- Show `hNext^[k + 1] u ∈ orb`! (Either `k + 1 ≤ card`, or by pigeonhole `hNext` repeats on `range (card + 1)`!)
      have hnext_in_orb : hNext (hNext^[k] u) ∈ orb := by
        by_cases hk' : k + 1 < (hullVerts V).card + 1
        · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hk', Function.iterate_succ_apply' hNext k u⟩
        · -- By pigeonhole on `Finset.range (card + 1)` mapping into `hullVerts V`, there exist `i < j ≤ card` with `hNext^[i] u = hNext^[j] u`,
          -- hence `hNext^[j - i] u = u` (since `hNext` is injective on `hullVerts V`), so `hNext^[k+1] u = hNext^[k + 1 - (j - i)] u ∈ orb`!
          have hcard_lt : (hullVerts V).card < (Finset.range ((hullVerts V).card + 1)).card := by
            rw [Finset.card_range]; omega
          obtain ⟨i, hi, j, hj, hij_ne, hij_eq⟩ :=
            Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (fun m _ => hiter_mem m)
          -- WLOG `i < j`:
          have hex_per : ∃ p : ℕ, 0 < p ∧ p ≤ (hullVerts V).card ∧ hNext^[p] u = u := by
            have hinj_step : ∀ a b : V, a ∈ hullVerts V → b ∈ hullVerts V → hNext a = hNext b → a = b := by
              intro a b ha hb heq
              have := congrArg hPrev heq
              rwa [hPrev_Next a ha, hPrev_Next b hb] at this
            have hcancel : ∀ n a b : ℕ, hNext^[n + a] u = hNext^[n + b] u → hNext^[a] u = hNext^[b] u := by
              intro n; induction n with
              | zero => intro a b h; simpa using h
              | succ n ih =>
                intro a b h
                apply ih
                apply hinj_step _ _ (hiter_mem _) (hiter_mem _)
                rw [← Function.iterate_succ_apply' hNext, ← Function.iterate_succ_apply' hNext]
                rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one]
                have h1 : n + a + 1 = n + 1 + a := by omega
                have h2 : n + b + 1 = n + 1 + b := by omega
                rwa [h1, h2]
            rcases lt_or_gt_of_ne hij_ne with hlt | hgt
            · refine ⟨j - i, by omega, by rw [Finset.mem_range] at hj; omega, ?_⟩
              apply hcancel i (j - i) 0
              have : i + (j - i) = j := by omega
              simpa [this] using hij_eq.symm
            · refine ⟨i - j, by omega, by rw [Finset.mem_range] at hi; omega, ?_⟩
              apply hcancel j (i - j) 0
              have : j + (i - j) = i := by omega
              simpa [this] using hij_eq
          obtain ⟨p, hp0, hple, hpeq⟩ := hex_per
          have hk_eq : k = (hullVerts V).card := by rw [Finset.mem_range] at hk_lt; omega
          refine Finset.mem_image.mpr ⟨k + 1 - p, Finset.mem_range.mpr (by omega), ?_⟩
          rw [← Function.iterate_succ_apply' hNext]
          have hadd : k + 1 = (k + 1 - p) + p := by omega
          conv_rhs => rw [Nat.succ_eq_add_one, hadd, Function.iterate_add_apply, hpeq]
      have hle_max := hx_max (hNext (hNext^[k] u)) hnext_in_orb
      have hy_mem : hNext (hNext^[k] u) ∈ hullVerts V := hNext_mem _ (hiter_mem k)
      have hprev_y : hPrev (hNext (hNext^[k] u)) = hNext^[k] u := hPrev_Next _ (hiter_mem k)
      have hnotlt : ¬ (polarAngle (sub2 (hNext (hNext^[k] u)) (hPrev (hNext (hNext^[k] u)))) <
          polarAngle (sub2 (hNext (hNext (hNext^[k] u))) (hNext (hNext^[k] u)))) := by
        rw [hprev_y]; exact not_lt.mpr hle_max
      have hu0_eq : hNext (hNext^[k] u) = u₀ := hwrap_only_u0 _ hy_mem hnotlt
      exact ⟨k + 1, by rw [Function.iterate_succ_apply']; exact hu0_eq⟩
    -- Since `hNext` is a finite bijection on `hullVerts V` and every `u` reaches `u₀`, every `u₁` reaches every `u₂`!
    intro u₁ hu₁ u₂ hu₂
    obtain ⟨k₁, hk₁⟩ := hreach_u0 u₁ hu₁
    obtain ⟨k₂, hk₂⟩ := hreach_u0 u₂ hu₂
    -- Find period `p > 0` of `u₀` (`hNext^[p] u₀ = u₀`), then `u₂ = hNext^[m] u₀` for `m` with `k₂ + m ≡ 0 (mod p)`!
    have hiter_u0 : ∀ k : ℕ, hNext^[k] u₀ ∈ hullVerts V := by
      intro k; induction k with
      | zero => exact hu₀_hull
      | succ k ih => rw [Function.iterate_succ_apply']; exact hNext_mem _ ih
    have hex_p : ∃ p : ℕ, 0 < p ∧ hNext^[p] u₀ = u₀ := by
      obtain ⟨r, hr⟩ := hreach_u0 (hNext u₀) (hNext_mem u₀ hu₀_hull)
      exact ⟨r + 1, Nat.succ_pos r, by rw [Function.iterate_succ_apply]; exact hr⟩
    obtain ⟨p, hp0, hpeq⟩ := hex_p
    have hper_mul : ∀ m : ℕ, hNext^[m * p] u₀ = u₀ := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hpeq, ih]
    -- Choose `m` large enough that `k₂ ≤ m * p`; then `hNext^[m * p - k₂] u₀ = u₂`!
    have hiter_inv : ∀ (n : ℕ) (a b : V), a ∈ hullVerts V → b ∈ hullVerts V →
        hNext^[n] a = hNext^[n] b → a = b := by
      intro n; induction n with
      | zero => intro a b _ _ h; exact h
      | succ n ih =>
        intro a b ha hb h
        apply ih a b ha hb
        have hstep : ∀ x y : V, x ∈ hullVerts V → y ∈ hullVerts V → hNext x = hNext y → x = y := by
          intro x y hx hy heq; have := congrArg hPrev heq; rwa [hPrev_Next x hx, hPrev_Next y hy] at this
        have hmem_a : ∀ m, hNext^[m] a ∈ hullVerts V := by
          intro m; induction m with | zero => exact ha | succ m hm => rw [Function.iterate_succ_apply']; exact hNext_mem _ hm
        have hmem_b : ∀ m, hNext^[m] b ∈ hullVerts V := by
          intro m; induction m with | zero => exact hb | succ m hm => rw [Function.iterate_succ_apply']; exact hNext_mem _ hm
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        exact hstep _ _ (hmem_a n) (hmem_b n) h
    have hle_mp : k₂ ≤ k₂ * p := Nat.le_mul_of_pos_right k₂ hp0
    have hreach_from_u0 : hNext^[k₂ * p - k₂] u₀ = u₂ := by
      apply hiter_inv k₂ _ _ (hiter_u0 _) hu₂
      rw [← Function.iterate_add_apply]
      have : k₂ + (k₂ * p - k₂) = k₂ * p := by omega
      rw [this, hper_mul k₂, hk₂]
    refine ⟨k₁ + (k₂ * p - k₂), ?_⟩
    rw [add_comm, Function.iterate_add_apply, hk₁, hreach_from_u0]
  -- Step 7: Compute `∑ u ∈ hullVerts V, ccwAngle (sub2 u (hPrev u)) (sub2 (hNext u) u) = 2π`!
  have hsum_ext : (∑ u ∈ hullVerts V, ccwAngle (sub2 u (hPrev u)) (sub2 (hNext u) u)) = 2 * Real.pi := by
    have hterm : ∀ u ∈ hullVerts V,
        ccwAngle (sub2 u (hPrev u)) (sub2 (hNext u) u) =
        (polarAngle (sub2 (hNext u) u) - polarAngle (sub2 u (hPrev u))) +
          (if polarAngle (sub2 u (hPrev u)) < polarAngle (sub2 (hNext u) u) then (0 : ℝ) else 2 * Real.pi) := by
      intro u hu
      have hcross : 0 < cross2 (sub2 u (hPrev u)) (sub2 (hNext u) u) := by
        have hne_pn : hNext u ≠ hPrev u := by
          intro heq
          -- `hNext (hNext u) = u`, contradicting `3 ≤ (hullVerts V).card` + `hsingle_cycle`? Even simpler: `3 ≤ V.card`!
          have hex_w : ∃ w : V, w ≠ u ∧ w ≠ hNext u := by
            by_contra h; push Not at h
            have hle : Fintype.card V ≤ 2 := by
              have : (Finset.univ : Finset V) ⊆ {u, hNext u} := by
                intro x _; simp only [Finset.mem_insert, Finset.mem_singleton]
                by_cases hx : x = u; exact Or.inl hx; exact Or.inr (h x hx)
              have := le_trans (Finset.card_le_card this) Finset.card_le_two; simpa using this
            rw [Fintype.card_coe] at hle; omega
          obtain ⟨w, hwu, hwn⟩ := hex_w
          have ha := (hNP_spec u hu).1.2 w (heq ▸ hwn) hwu
          have hb := (hNP_spec u hu).2.1.2 w hwu hwn
          rw [← heq] at ha
          have : orient (hNext u) u w = -orient u (hNext u) w := by unfold orient cross2 sub2; ring
          linarith
        have h1 := (hNP_spec u hu).1.2 (hNext u) hne_pn (hNP_spec u hu).2.1.1.symm
        have : cross2 (sub2 u (hPrev u)) (sub2 (hNext u) u) = orient (hPrev u) u (hNext u) := by
          unfold orient cross2 sub2; ring
        linarith
      rw [ccwAngle_eq_polarAngle_sub hcross]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcancel : (∑ u ∈ hullVerts V, polarAngle (sub2 (hNext u) u)) =
        ∑ u ∈ hullVerts V, polarAngle (sub2 u (hPrev u)) := by
      refine Finset.sum_bij (fun u _ => hNext u) (fun u hu => hNext_mem u hu) ?_ ?_ ?_
      · intro u₁ hu₁ u₂ hu₂ heq
        have := congrArg hPrev heq
        rwa [hPrev_Next u₁ hu₁, hPrev_Next u₂ hu₂] at this
      · intro v hv
        exact ⟨hPrev v, hPrev_mem v hv, hNext_Prev v hv⟩
      · intro u hu; rw [hPrev_Next u hu]
    rw [hcancel, sub_self, zero_add]
    -- Show `¬(polarAngle(u₀ - hPrev u₀) < polarAngle(hNext u₀ - u₀))`!
    have hu0_wraps : ¬ (polarAngle (sub2 u₀ (hPrev u₀)) < polarAngle (sub2 (hNext u₀) u₀)) := by
      intro hlt_u0
      have hall_lt : ∀ u ∈ hullVerts V,
          polarAngle (sub2 u (hPrev u)) < polarAngle (sub2 (hNext u) u) := by
        intro u hu
        by_contra hnot
        have hu0 : u = u₀ := hwrap_only_u0 u hu hnot
        rw [hu0] at hnot
        exact hnot hlt_u0
      -- Wait: if `<` held for ALL `u`, summing `ccwAngle = polarAngle(next) - polarAngle(prev)` gives `0`, contradicting `> 0`!
      have hsum0 : (∑ u ∈ hullVerts V,
          if polarAngle (sub2 u (hPrev u)) < polarAngle (sub2 (hNext u) u) then (0 : ℝ) else 2 * Real.pi) = 0 := by
        apply Finset.sum_eq_zero; intro u hu; simp [hall_lt u hu]
      have hpos : 0 < ∑ u ∈ hullVerts V, ccwAngle (sub2 u (hPrev u)) (sub2 (hNext u) u) := by
        apply Finset.sum_pos
        · intro u hu
          have hne_pn : hNext u ≠ hPrev u := by
            intro heq
            have hex_w : ∃ w : V, w ≠ u ∧ w ≠ hNext u := by
              by_contra h; push Not at h
              have hle : Fintype.card V ≤ 2 := by
                have : (Finset.univ : Finset V) ⊆ {u, hNext u} := by
                  intro x _; simp only [Finset.mem_insert, Finset.mem_singleton]
                  by_cases hx : x = u; exact Or.inl hx; exact Or.inr (h x hx)
                have := le_trans (Finset.card_le_card this) Finset.card_le_two; simpa using this
              rw [Fintype.card_coe] at hle; omega
            obtain ⟨w, hwu, hwn⟩ := hex_w
            have ha := (hNP_spec u hu).1.2 w (heq ▸ hwn) hwu
            have hb := (hNP_spec u hu).2.1.2 w hwu hwn
            rw [← heq] at ha
            have : orient (hNext u) u w = -orient u (hNext u) w := by unfold orient cross2 sub2; ring
            linarith
          have h1 := (hNP_spec u hu).1.2 (hNext u) hne_pn (hNP_spec u hu).2.1.1.symm
          have hc : 0 < cross2 (sub2 u (hPrev u)) (sub2 (hNext u) u) := by
            have : cross2 (sub2 u (hPrev u)) (sub2 (hNext u) u) = orient (hPrev u) u (hNext u) := by
              unfold orient cross2 sub2; ring
            linarith
          exact (ccwAngle_pos_lt_pi hc).1
        · exact ⟨u₀, hu₀_hull⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcancel,
        sub_self, zero_add, hsum0] at hpos
      linarith
    rw [Finset.sum_eq_single u₀]
    · simp only [hu0_wraps, ↓reduceIte]
    · intro u hu hne
      have hlt : polarAngle (sub2 u (hPrev u)) < polarAngle (sub2 (hNext u) u) := by
        by_contra hnot; exact hne (hwrap_only_u0 u hu hnot)
      simp only [hlt, ↓reduceIte]
    · intro h; exact absurd hu₀_hull h
  refine ⟨hH_card3, hNext, hPrev, ?_, hsingle_cycle, hsum_ext⟩
  intro u hu
  have ⟨h1, h2, h3, h4⟩ := hNP_spec u hu
  exact ⟨hNext_mem u hu, hPrev_mem u hu, hPrev_Next u hu, hNext_Prev u hu, h2, h1, h4, h3⟩

/-- Exact Euler triangulation formula for `MaxStraightPlanar V G` on `≥ 3` vertices in general position:
`G.edgeFinset.card = 3 * V.card - (hullVerts V).card - 3`, with `3 ≤ (hullVerts V).card`,
and `(emptyTriSet V G).card = 3 * (2 * V.card - (hullVerts V).card - 2)`. -/
theorem maxStraightPlanar_euler {V : Finset P2} (hgp : InGeneralPosition V)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : MaxStraightPlanar V G) (hV : 3 ≤ V.card) :
    3 ≤ (hullVerts V).card ∧
    G.edgeFinset.card = 3 * V.card - (hullVerts V).card - 3 ∧
    (emptyTriSet V G).card = 3 * (2 * V.card - (hullVerts V).card - 2) := by
  classical
  obtain ⟨hH3, hNext, hPrev, hNP, _, hsum_ext⟩ := hull_cycle_and_angle_sum hgp hG hV
  -- Step 1: Total angle sum `S := ∑ t ∈ emptyTriSet V G, ccwAngle (t.2.1 - t.1) (t.2.2 - t.1)`.
  set S : ℝ := ∑ t ∈ emptyTriSet V G, ccwAngle (sub2 t.2.1 t.1) (sub2 t.2.2 t.1)
  -- Side A (by cyclic rotation of `emptyTriSet V G` + `triangle_angle_sum`): `3 * S = (emptyTriSet V G).card * π`!
  have hrot_mem : ∀ t ∈ emptyTriSet V G, (t.2.1, t.2.2, t.1) ∈ emptyTriSet V G := by
    intro t ht
    simp only [emptyTriSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with ⟨hor, ha1, ha2, ha3, hempty⟩
    refine ⟨by rw [← orient_cycle]; exact hor, ha2, ha3, ha1, ?_⟩
    intro z hz
    exact hempty z ⟨hz.2.2, hz.1, hz.2.1⟩
  have hS_rot1 : S = ∑ t ∈ emptyTriSet V G, ccwAngle (sub2 t.2.2 t.2.1) (sub2 t.1 t.2.1) := by
    dsimp [S]
    refine Finset.sum_bij (fun t _ => (t.2.2, t.1, t.2.1))
      (fun t ht => hrot_mem _ (hrot_mem _ ht)) ?_ ?_ ?_
    · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg (fun x => x.2.1) heq
      have h3 := congrArg (fun x => x.2.2) heq
      dsimp at h1 h2 h3; subst h1; subst h2; subst h3; rfl
    · rintro ⟨a, b, c⟩ ht
      refine ⟨(b, c, a), hrot_mem _ ht, rfl⟩
    · intro t _; rfl
  have hS_rot2 : S = ∑ t ∈ emptyTriSet V G, ccwAngle (sub2 t.1 t.2.2) (sub2 t.2.1 t.2.2) := by
    rw [hS_rot1]
    refine Finset.sum_bij (fun t _ => (t.2.2, t.1, t.2.1))
      (fun t ht => hrot_mem _ (hrot_mem _ ht)) ?_ ?_ ?_
    · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg (fun x => x.2.1) heq
      have h3 := congrArg (fun x => x.2.2) heq
      dsimp at h1 h2 h3; subst h1; subst h2; subst h3; rfl
    · rintro ⟨a, b, c⟩ ht
      refine ⟨(b, c, a), hrot_mem _ ht, rfl⟩
    · intro t _; rfl
  have h3S : 3 * S = ((emptyTriSet V G).card : ℝ) * Real.pi := by
    have hsum3 : S + S + S =
        ∑ t ∈ emptyTriSet V G,
          (ccwAngle (sub2 t.2.1 t.1) (sub2 t.2.2 t.1) +
           ccwAngle (sub2 t.2.2 t.2.1) (sub2 t.1 t.2.1) +
           ccwAngle (sub2 t.1 t.2.2) (sub2 t.2.1 t.2.2)) := by
      conv_lhs => rw [show S + S + S = S + (∑ t ∈ emptyTriSet V G, ccwAngle (sub2 t.2.2 t.2.1) (sub2 t.1 t.2.1)) +
        (∑ t ∈ emptyTriSet V G, ccwAngle (sub2 t.1 t.2.2) (sub2 t.2.1 t.2.2)) by rw [← hS_rot1, ← hS_rot2]]
      dsimp [S]
      simp only [← Finset.sum_add_distrib]
    have hpi_each : ∀ t ∈ emptyTriSet V G,
        ccwAngle (sub2 t.2.1 t.1) (sub2 t.2.2 t.1) +
        ccwAngle (sub2 t.2.2 t.2.1) (sub2 t.1 t.2.1) +
        ccwAngle (sub2 t.1 t.2.2) (sub2 t.2.1 t.2.2) = Real.pi := by
      intro t ht
      simp only [emptyTriSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
      exact triangle_angle_sum ht.1
    rw [Finset.sum_congr rfl hpi_each, Finset.sum_const, nsmul_eq_mul] at hsum3
    linarith
  -- Side B (group `emptyTriSet V G` by `t.1 = u`): `S = (2 * V.card - (hullVerts V).card - 2) * π`!
  have hS_vert : S = (2 * (V.card : ℝ) - ((hullVerts V).card : ℝ) - 2) * Real.pi := by
    have hfiber : S = ∑ u : V, ∑ t ∈ (emptyTriSet V G).filter (fun t => t.1 = u),
        ccwAngle (sub2 t.2.1 t.1) (sub2 t.2.2 t.1) := by
      dsimp [S]
      exact (Finset.sum_fiberwise_of_maps_to (g := fun t : V × V × V => t.1)
        (t := (Finset.univ : Finset V))
        (f := fun t : V × V × V => ccwAngle (sub2 t.2.1 t.1) (sub2 t.2.2 t.1))
        (fun _ _ => Finset.mem_univ _)).symm
    rw [hfiber]
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
      (fun u => u ∈ hullVerts V)
      (fun u => ∑ t ∈ (emptyTriSet V G).filter (fun t => t.1 = u),
        ccwAngle (sub2 t.2.1 t.1) (sub2 t.2.2 t.1))).symm
    rw [hpart]
    have hsum_hull : (∑ u ∈ Finset.univ.filter (fun u => u ∈ hullVerts V),
        ∑ t ∈ (emptyTriSet V G).filter (fun t => t.1 = u),
          ccwAngle (sub2 t.2.1 t.1) (sub2 t.2.2 t.1)) =
        ((hullVerts V).card : ℝ) * Real.pi - 2 * Real.pi := by
      have hf_eq : Finset.univ.filter (fun u => u ∈ hullVerts V) = hullVerts V := by ext u; simp
      rw [hf_eq]
      have heach : ∀ u ∈ hullVerts V,
          (∑ t ∈ (emptyTriSet V G).filter (fun t => t.1 = u),
            ccwAngle (sub2 t.2.1 t.1) (sub2 t.2.2 t.1)) =
          Real.pi - ccwAngle (sub2 u (hPrev u)) (sub2 (hNext u) u) := by
        intro u hu
        rcases vertex_angle_sum_analysis hgp hG hV u with ⟨_, hno, _⟩ | ⟨vi, vo, h1, h2, _, _, hsum⟩
        · exact absurd (hNP u hu).2.2.2.2.1 (hno (hNext u))
        · have hvi : vi = hPrev u := (hNP u hu).2.2.2.2.2.2.2 vi h1
          have hvo : vo = hNext u := (hNP u hu).2.2.2.2.2.2.1 vo h2
          rw [hsum, hvi, hvo]
      rw [Finset.sum_congr rfl heach, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_ext]
    have hsum_int : (∑ u ∈ Finset.univ.filter (fun u => u ∉ hullVerts V),
        ∑ t ∈ (emptyTriSet V G).filter (fun t => t.1 = u),
          ccwAngle (sub2 t.2.1 t.1) (sub2 t.2.2 t.1)) =
        (((Finset.univ.filter (fun u => u ∉ hullVerts V)).card : ℝ)) * (2 * Real.pi) := by
      have heach : ∀ u ∈ Finset.univ.filter (fun u => u ∉ hullVerts V),
          (∑ t ∈ (emptyTriSet V G).filter (fun t => t.1 = u),
            ccwAngle (sub2 t.2.1 t.1) (sub2 t.2.2 t.1)) = 2 * Real.pi := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases vertex_angle_sum_analysis hgp hG hV u with ⟨_, _, hsum⟩ | ⟨_, vo, _, h2, _, _, _⟩
        · exact hsum
        · exfalso; apply hu
          simp only [hullVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨vo, h2⟩
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
    have hcard_split : (Finset.univ.filter (fun u => u ∉ hullVerts V)).card + (hullVerts V).card = V.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (p := fun u => u ∈ hullVerts V)
      have hf_eq : Finset.univ.filter (fun u => u ∈ hullVerts V) = hullVerts V := by ext u; simp
      rw [hf_eq, Finset.card_univ, Fintype.card_coe] at h1
      omega
    have hcard_r : ((Finset.univ.filter (fun u => u ∉ hullVerts V)).card : ℝ) =
        (V.card : ℝ) - ((hullVerts V).card : ℝ) := by
      have : ((Finset.univ.filter (fun u => u ∉ hullVerts V)).card : ℝ) + ((hullVerts V).card : ℝ) = (V.card : ℝ) := by
        exact_mod_cast hcard_split
      linarith
    rw [hsum_hull, hsum_int, hcard_r]; ring
  -- Step 2: Count directed edges `D_edges` (`card = 2 * E`) = `D_outer` (`card = h`) + `D_inner` (`card = (emptyTriSet V G).card`)!
  let D_edges : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter (fun e => G.Adj e.1 e.2)
  let D_outer : Finset (V × V) := D_edges.filter (fun e => IsHullEdge V e.2 e.1)
  let D_inner : Finset (V × V) := D_edges.filter (fun e => ¬ IsHullEdge V e.2 e.1)
  have hD_card : D_edges.card = 2 * G.edgeFinset.card := by
    have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges G
    have h2 : D_edges.card = ∑ u : V, G.degree u := by
      have hfib : D_edges.card = ∑ u : V, (D_edges.filter (fun e => e.1 = u)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      apply Finset.sum_congr rfl
      intro u _
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
      · intro e he
        simp only [D_edges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at he
        rw [SimpleGraph.mem_neighborFinset, ← he.2]; exact he.1
      · intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_filter] at he₁ he₂
        exact Prod.ext (he₁.2.trans he₂.2.symm) heq
      · intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        exact ⟨(u, v), by simp [D_edges, hv], rfl⟩
    omega
  have hD_outer_card : D_outer.card = (hullVerts V).card := by
    refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
    · intro e he
      simp only [D_outer, D_edges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at he
      simp only [hullVerts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨e.1, he.2⟩
    · intro e₁ he₁ e₂ he₂ heq
      simp only [D_outer, D_edges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at he₁ he₂
      have hm : e₁.2 ∈ hullVerts V := by
        simp only [hullVerts, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨e₁.1, he₁.2⟩
      have h1 : e₁.1 = hNext e₁.2 := (hNP e₁.2 hm).2.2.2.2.2.2.1 e₁.1 he₁.2
      have h2 : e₂.1 = hNext e₁.2 := (hNP e₁.2 hm).2.2.2.2.2.2.1 e₂.1 (heq ▸ he₂.2)
      exact Prod.ext (h1.trans h2.symm) heq
    · intro u hu
      have hh : IsHullEdge V u (hNext u) := (hNP u hu).2.2.2.2.1
      have hadj : G.Adj (hNext u) u := (hull_edge_adj hG hh).symm
      exact ⟨(hNext u, u), by simp [D_outer, D_edges, hadj, hh], rfl⟩
  have hD_inner_card : D_inner.card = (emptyTriSet V G).card := by
    symm
    refine Finset.card_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_
    · intro t ht
      simp only [emptyTriSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
      simp only [D_inner, D_edges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨ht.2.1, fun hh => ?_⟩
      have hne1 : t.2.2 ≠ t.2.1 := ht.2.2.1.ne.symm
      have hne2 : t.2.2 ≠ t.1 := ht.2.2.2.1.ne
      have hpos := hh.2 t.2.2 hne1 hne2
      have : orient t.2.1 t.1 t.2.2 = -orient t.1 t.2.1 t.2.2 := by unfold orient cross2 sub2; ring
      linarith
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [emptyTriSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht₁ ht₂
      have h1 : t₁.1 = t₂.1 := congrArg (Prod.fst : V × V → V) heq
      have h2 : t₁.2.1 = t₂.2.1 := congrArg (Prod.snd : V × V → V) heq
      rcases t₁ with ⟨a1, b1, c1⟩; rcases t₂ with ⟨a2, b2, c2⟩
      dsimp at h1 h2; subst h1; subst h2
      have h3 := empty_left_triangle_unique hgp hG.toStraightPlanar
        ht₁.1 ht₁.2.2.2.1.symm ht₁.2.2.1 ht₁.2.2.2.2
        ht₂.1 ht₂.2.2.2.1.symm ht₂.2.2.1 ht₂.2.2.2.2
      subst h3; rfl
    · intro e he
      simp only [D_inner, D_edges, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at he
      have hex_left : ∃ w : V, 0 < orient e.1 e.2 w := by
        by_contra hno; push Not at hno
        apply he.2
        refine ⟨he.1.ne.symm, ?_⟩
        intro w hw2 hw1
        have hne0 := hgp e.1 e.1.2 e.2 e.2.2 w w.2 (Subtype.coe_ne_coe.mpr he.1.ne)
          (Subtype.coe_ne_coe.mpr hw2.symm) (Subtype.coe_ne_coe.mpr hw1.symm)
        have hlt : orient e.1 e.2 w < 0 := lt_of_le_of_ne (hno w) hne0
        have : orient e.2 e.1 w = -orient e.1 e.2 w := by unfold orient cross2 sub2; ring
        linarith
      obtain ⟨w, hw_pos, huw, hvw, hempty, _⟩ := left_triangle_exists hgp hG he.1 hex_left
      refine ⟨(e.1, e.2, w), ?_, rfl⟩
      simp only [emptyTriSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨hw_pos, he.1, hvw, huw.symm, hempty⟩
  have hD_split : D_outer.card + D_inner.card = D_edges.card :=
    Finset.card_filter_add_card_filter_not (s := D_edges) (p := fun e => IsHullEdge V e.2 e.1)
  -- Step 3: Solve the integer equations from `3 * S = |TriOrd| * π` and `S = (2n - h - 2) * π`!
  have htri_eq_r : ((emptyTriSet V G).card : ℝ) = 3 * (2 * (V.card : ℝ) - ((hullVerts V).card : ℝ) - 2) := by
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hmul : ((emptyTriSet V G).card : ℝ) * Real.pi =
        (3 * (2 * (V.card : ℝ) - ((hullVerts V).card : ℝ) - 2)) * Real.pi := by
      linarith [h3S, hS_vert]
    exact mul_right_cancel₀ hpi_ne hmul
  have hH_le_V : (hullVerts V).card ≤ V.card := by
    have := Finset.card_le_univ (hullVerts V); rwa [Fintype.card_coe] at this
  have htri_nat : (emptyTriSet V G).card = 3 * (2 * V.card - (hullVerts V).card - 2) := by
    have h1 : ((emptyTriSet V G).card : ℝ) + 3 * ((hullVerts V).card : ℝ) + 6 = 6 * (V.card : ℝ) := by
      linarith
    have h2 : (emptyTriSet V G).card + 3 * (hullVerts V).card + 6 = 6 * V.card := by
      exact_mod_cast h1
    omega
  refine ⟨hH3, ?_, htri_nat⟩
  omega

/-- Planar edge bound for ANY straight-line planar graph on `≥ 3` vertices (no general-position
assumption required!): `G.edgeFinset.card ≤ 3 * V.card - 6`. -/
theorem straightPlanar_edge_le {V : Finset P2} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : StraightPlanar V G) (hV : 3 ≤ V.card) :
    G.edgeFinset.card ≤ 3 * V.card - 6 := by
  classical
  obtain ⟨V', e, hgp', hSP'⟩ := straightPlanar_to_general_position hG
  let G' : SimpleGraph V' := G.map e.toEmbedding
  obtain ⟨Gmax, hle, hmax⟩ := exists_maxStraightPlanar hgp' hSP'
  have hV' : 3 ≤ V'.card := by
    have hcard : Fintype.card V = Fintype.card V' := Fintype.card_congr e
    rw [Fintype.card_coe, Fintype.card_coe] at hcard; omega
  have ⟨hH3, hE_eq, _⟩ := maxStraightPlanar_euler hgp' hmax hV'
  have hG_le_G' : G.edgeFinset.card = G'.edgeFinset.card := by
    refine Finset.card_bij (fun s _ => Sym2.map e s) ?_ ?_ ?_
    · intro s hs
      induction s using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at hs ⊢
        change G'.Adj (e a) (e b)
        exact ⟨fun h => hs.ne (e.injective h), a, b, hs, rfl, rfl⟩
    · intro s₁ _ s₂ _ heq
      exact Sym2.map.injective e.injective heq
    · intro s hs
      induction s using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at hs
        rcases hs with ⟨_, a0, b0, hab, rfl, rfl⟩
        exact ⟨s(a0, b0), SimpleGraph.mem_edgeFinset.mpr hab, rfl⟩
  have hG'_le_max : G'.edgeFinset.card ≤ Gmax.edgeFinset.card :=
    Finset.card_le_card (fun s hs => SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_mono hle (SimpleGraph.mem_edgeFinset.mp hs)))
  have hV_eq : V.card = V'.card := by
    have := Fintype.card_congr e; rwa [Fintype.card_coe, Fintype.card_coe] at this
  omega

/-!
## Part 3: Exact Finite Binomial Crossing Number Inequality (Simple & Multigraph)
-/

/-- Exact finite Bernoulli subset expectation: for any `T ⊆ U` and `p : ℝ`,
`∑ S ⊆ U with T ⊆ S, p^|S| (1 - p)^(|U| - |S|) = p^|T|`. -/
lemma sum_pow_sub_filter_subset {α : Type*} [DecidableEq α] (U T : Finset α)
    (hTU : T ⊆ U) (p : ℝ) :
    (∑ S ∈ U.powerset.filter (fun S => T ⊆ S),
      p ^ S.card * (1 - p) ^ (U.card - S.card)) = p ^ T.card := by
  -- Biject `S ∈ U.powerset.filter (T ⊆ ·)` with `R ∈ (U \ T).powerset` via `R ↦ T ∪ R`!
  have hbij :
      (∑ S ∈ U.powerset.filter (fun S => T ⊆ S),
        p ^ S.card * (1 - p) ^ (U.card - S.card)) =
      ∑ R ∈ (U \ T).powerset,
        p ^ T.card * (p ^ R.card * (1 - p) ^ ((U \ T).card - R.card)) := by
    symm
    refine Finset.sum_bij (fun R _ => T ∪ R) ?_ ?_ ?_ ?_
    · intro R hR
      rw [Finset.mem_powerset] at hR
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hTU (le_trans hR Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro R₁ hR₁ R₂ hR₂ heq
      rw [Finset.mem_powerset] at hR₁ hR₂
      have hd1 : Disjoint T R₁ := Disjoint.mono_right hR₁ disjoint_sdiff_self_right
      have hd2 : Disjoint T R₂ := Disjoint.mono_right hR₂ disjoint_sdiff_self_right
      ext x; constructor <;> intro hx
      · have hxU : x ∈ T ∪ R₂ := heq ▸ Finset.mem_union_right T hx
        rcases Finset.mem_union.mp hxU with hxT | hx2
        · exact absurd hxT (Finset.disjoint_right.mp hd1 hx)
        · exact hx2
      · have hxU : x ∈ T ∪ R₁ := heq.symm ▸ Finset.mem_union_right T hx
        rcases Finset.mem_union.mp hxU with hxT | hx1
        · exact absurd hxT (Finset.disjoint_right.mp hd2 hx)
        · exact hx1
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      refine ⟨S \ T, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS.1 le_rfl), ?_⟩
      exact Finset.union_sdiff_of_subset hS.2
    · intro R hR
      rw [Finset.mem_powerset] at hR
      have hd : Disjoint T R := Disjoint.mono_right hR disjoint_sdiff_self_right
      have hcard_u : (T ∪ R).card = T.card + R.card := Finset.card_union_of_disjoint hd
      have hcard_diff : (U \ T).card = U.card - T.card := Finset.card_sdiff_of_subset hTU
      have hsub_eq : U.card - (T ∪ R).card = (U \ T).card - R.card := by omega
      rw [hsub_eq, hcard_u, pow_add]; ring
  rw [hbij, ← Finset.mul_sum]
  -- Now `∑ R ∈ A.powerset, p^|R| (1-p)^(|A| - |R|) = (p + (1 - p))^|A| = 1`!
  have hbinom : ∀ (A : Finset α),
      (∑ R ∈ A.powerset, p ^ R.card * (1 - p) ^ (A.card - R.card)) = 1 := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (by
          intro R₁ hR₁ R₂ hR₂ heq
          rw [Finset.mem_coe, Finset.mem_powerset] at hR₁ hR₂
          have ha1 : a ∉ R₁ := fun h => ha (hR₁ h)
          have ha2 : a ∉ R₂ := fun h => ha (hR₂ h)
          have := congrArg (fun S => S.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this)]
        have h1 : (∑ R ∈ A.powerset, p ^ R.card * (1 - p) ^ ((insert a A).card - R.card)) =
            (1 - p) * ∑ R ∈ A.powerset, p ^ R.card * (1 - p) ^ (A.card - R.card) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro R hR
          rw [Finset.mem_powerset] at hR
          have hle : R.card ≤ A.card := Finset.card_le_card hR
          rw [Finset.card_insert_of_notMem ha]
          have hsub : A.card + 1 - R.card = (A.card - R.card) + 1 := by omega
          rw [hsub, pow_succ]; ring
        have h2 : (∑ R ∈ A.powerset, p ^ (insert a R).card * (1 - p) ^ ((insert a A).card - (insert a R).card)) =
            p * ∑ R ∈ A.powerset, p ^ R.card * (1 - p) ^ (A.card - R.card) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro R hR
          rw [Finset.mem_powerset] at hR
          have haR : a ∉ R := fun h => ha (hR h)
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haR]
          have hsub : A.card + 1 - (R.card + 1) = A.card - R.card := by omega
          rw [hsub, pow_succ]; ring
        rw [h1, h2, ih]; ring
      · rw [Finset.disjoint_left]
        intro S hS1 hS2
        rw [Finset.mem_image] at hS2
        rcases hS2 with ⟨R, _, rfl⟩
        rw [Finset.mem_powerset] at hS1
        exact ha (hS1 (Finset.mem_insert_self a R))
  rw [hbinom (U \ T), mul_one]

/-- Abstract Crossing Number Inequality:
Given a finite simple graph `G` on `V` (`n = |V|`, `e = |E(G)|`) and a finite set `C` of
crossing edge-pairs `{e₁, e₂}` where each pair consists of two **vertex-disjoint** edges of `G`
(4 distinct vertices), if every induced subgraph `G[S]` satisfies the linear bound
`e(G[S]) ≤ 3 * |S| + cr(G[S])`, then `e ^ 3 ≤ 64 * n ^ 2 * |C| + 64 * n ^ 3`, and in particular
when `4 * n ≤ e`, `(e : ℝ) ^ 3 / (64 * (n : ℝ) ^ 2) ≤ (C.card : ℝ)`. -/
theorem crossing_lemma_abstract {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset (Sym2 (Sym2 V)))
    (hC_disj : ∀ c ∈ C, ∃ a₁ b₁ a₂ b₂ : V,
      c = s(s(a₁, b₁), s(a₂, b₂)) ∧ G.Adj a₁ b₁ ∧ G.Adj a₂ b₂ ∧
      ({a₁, b₁, a₂, b₂} : Finset V).card = 4)
    (hlin : ∀ S : Finset V,
      ((G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)).card : ℝ) ≤
        3 * (S.card : ℝ) +
        ((C.filter (fun c => ∀ e ∈ c, ∀ v ∈ e, v ∈ S)).card : ℝ)) :
    (G.edgeFinset.card : ℝ) ^ 3 ≤
      64 * (Fintype.card V : ℝ) ^ 2 * (C.card : ℝ) + 64 * (Fintype.card V : ℝ) ^ 3 := by
  classical
  set n : ℕ := Fintype.card V
  set e : ℕ := G.edgeFinset.card
  by_cases hsmall : (e : ℝ) ≤ 4 * (n : ℝ)
  · have h1 : (e : ℝ) ^ 3 ≤ (4 * (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg e) hsmall 3
    have h2 : (4 * (n : ℝ)) ^ 3 = 64 * (n : ℝ) ^ 3 := by ring
    have h3 : 0 ≤ 64 * (n : ℝ) ^ 2 * (C.card : ℝ) := by positivity
    linarith
  · push Not at hsmall
    have he_pos : (0 : ℝ) < (e : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    set p : ℝ := 4 * (n : ℝ) / (e : ℝ)
    have hp0 : 0 ≤ p := div_nonneg (by positivity) (le_of_lt he_pos)
    have hp1 : p ≤ 1 := (div_le_one he_pos).mpr (le_of_lt hsmall)
    let U : Finset V := Finset.univ
    have hU_card : U.card = n := Finset.card_univ
    let wt : Finset V → ℝ := fun S => p ^ S.card * (1 - p) ^ (U.card - S.card)
    have hwt_nn : ∀ S : Finset V, 0 ≤ wt S := fun S =>
      mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
    -- Sum `wt S * (e(S)) ≤ wt S * (3 |S| + cr(S))` over all `S ∈ U.powerset`!
    have hsum_le :
        (∑ S ∈ U.powerset, wt S * ((G.edgeFinset.filter (fun x => ∀ v ∈ x, v ∈ S)).card : ℝ)) ≤
        (∑ S ∈ U.powerset, wt S * (3 * (S.card : ℝ))) +
        (∑ S ∈ U.powerset, wt S * ((C.filter (fun c => ∀ x ∈ c, ∀ v ∈ x, v ∈ S)).card : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro S _
      have := mul_le_mul_of_nonneg_left (hlin S) (hwt_nn S)
      linarith
    -- Expectation 1: `∑ wt S * |S| = p * n`!
    have hE_V : (∑ S ∈ U.powerset, wt S * (S.card : ℝ)) = p * (n : ℝ) := by
      have hcard_eq : ∀ S : Finset V, (S.card : ℝ) = ∑ v ∈ U, if v ∈ S then (1 : ℝ) else 0 := by
        intro S; rw [Finset.sum_boole]; congr 1; congr 1; ext v; simp [U]
      simp_rw [hcard_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      have heach : ∀ v ∈ U, (∑ S ∈ U.powerset, wt S * if v ∈ S then (1 : ℝ) else 0) = p := by
        intro v hv
        rw [show (∑ S ∈ U.powerset, wt S * if v ∈ S then (1 : ℝ) else 0) =
            ∑ S ∈ U.powerset.filter (fun S => {v} ⊆ S), wt S by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro S _
          simp only [Finset.singleton_subset_iff]; split_ifs <;> ring]
        have := sum_pow_sub_filter_subset U {v} (Finset.singleton_subset_iff.mpr hv) p
        simpa [wt] using this
      rw [Finset.sum_congr rfl heach, Finset.sum_const, hU_card, nsmul_eq_mul]; ring
    -- Expectation 2: `∑ wt S * e(S) = p ^ 2 * e`!
    have hE_E : (∑ S ∈ U.powerset, wt S * ((G.edgeFinset.filter (fun x => ∀ v ∈ x, v ∈ S)).card : ℝ)) =
        p ^ 2 * (e : ℝ) := by
      have hcard_eq : ∀ S : Finset V,
          ((G.edgeFinset.filter (fun x => ∀ v ∈ x, v ∈ S)).card : ℝ) =
          ∑ x ∈ G.edgeFinset, if ∀ v ∈ x, v ∈ S then (1 : ℝ) else 0 := by
        intro S; rw [Finset.sum_boole]
      simp_rw [hcard_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      have heach : ∀ x ∈ G.edgeFinset,
          (∑ S ∈ U.powerset, wt S * if ∀ v ∈ x, v ∈ S then (1 : ℝ) else 0) = p ^ 2 := by
        intro x hx
        induction x using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := (SimpleGraph.mem_edgeFinset.mp hx).ne
          have hT_card : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
          rw [show (∑ S ∈ U.powerset, wt S * if ∀ v ∈ s(a, b), v ∈ S then (1 : ℝ) else 0) =
              ∑ S ∈ U.powerset.filter (fun S => {a, b} ⊆ S), wt S by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro S _
            have hiff : (∀ v ∈ s(a, b), v ∈ S) ↔ ({a, b} : Finset V) ⊆ S := by
              simp [Finset.insert_subset_iff]
            simp only [hiff]; split_ifs <;> ring]
          have := sum_pow_sub_filter_subset U {a, b} (Finset.subset_univ _) p
          simpa [wt, hT_card] using this
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]; ring
    -- Expectation 3: `∑ wt S * cr(S) = p ^ 4 * C.card`!
    have hE_C : (∑ S ∈ U.powerset, wt S * ((C.filter (fun c => ∀ x ∈ c, ∀ v ∈ x, v ∈ S)).card : ℝ)) =
        p ^ 4 * (C.card : ℝ) := by
      have hcard_eq : ∀ S : Finset V,
          ((C.filter (fun c => ∀ x ∈ c, ∀ v ∈ x, v ∈ S)).card : ℝ) =
          ∑ c ∈ C, if ∀ x ∈ c, ∀ v ∈ x, v ∈ S then (1 : ℝ) else 0 := by
        intro S; rw [Finset.sum_boole]
      simp_rw [hcard_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      have heach : ∀ c ∈ C,
          (∑ S ∈ U.powerset, wt S * if ∀ x ∈ c, ∀ v ∈ x, v ∈ S then (1 : ℝ) else 0) = p ^ 4 := by
        intro c hc
        obtain ⟨a₁, b₁, a₂, b₂, rfl, _, _, hcard4⟩ := hC_disj c hc
        rw [show (∑ S ∈ U.powerset, wt S * if ∀ x ∈ s(s(a₁, b₁), s(a₂, b₂)), ∀ v ∈ x, v ∈ S then (1 : ℝ) else 0) =
            ∑ S ∈ U.powerset.filter (fun S => ({a₁, b₁, a₂, b₂} : Finset V) ⊆ S), wt S by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro S _
          have hiff : (∀ x ∈ s(s(a₁, b₁), s(a₂, b₂)), ∀ v ∈ x, v ∈ S) ↔
              ({a₁, b₁, a₂, b₂} : Finset V) ⊆ S := by
            simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            constructor
            · intro h
              exact ⟨h _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_left _ _),
                h _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _),
                h _ (Sym2.mem_mk_right _ _) _ (Sym2.mem_mk_left _ _),
                h _ (Sym2.mem_mk_right _ _) _ (Sym2.mem_mk_right _ _)⟩
            · rintro ⟨h1, h2, h3, h4⟩ x hx v hv
              rw [Sym2.mem_iff] at hx
              rcases hx with rfl | rfl <;> (rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption)
          simp only [hiff]; split_ifs <;> ring]
        have := sum_pow_sub_filter_subset U {a₁, b₁, a₂, b₂} (Finset.subset_univ _) p
        simpa [wt, hcard4] using this
      rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]; ring
    have hE_3V : (∑ S ∈ U.powerset, wt S * (3 * (S.card : ℝ))) = 3 * p * (n : ℝ) := by
      have : (∑ S ∈ U.powerset, wt S * (3 * (S.card : ℝ))) =
          3 * ∑ S ∈ U.powerset, wt S * (S.card : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _; ring
      rw [this, hE_V]; ring
    rw [hE_E, hE_3V, hE_C] at hsum_le
    -- Plug `p = 4 * n / e` into `p^2 * e ≤ 3 * p * n + p^4 * C.card`!
    -- Multiply by `e ^ 4 > 0`:
    have he4_pos : 0 < (e : ℝ) ^ 4 := pow_pos he_pos 4
    have hmul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt he4_pos)
    have hlhs : (e : ℝ) ^ 4 * (p ^ 2 * (e : ℝ)) = 16 * (n : ℝ) ^ 2 * (e : ℝ) ^ 3 := by
      dsimp [p]; field_simp [ne_of_gt he_pos]; ring
    have hrhs : (e : ℝ) ^ 4 * (3 * p * (n : ℝ) + p ^ 4 * (C.card : ℝ)) =
        12 * (n : ℝ) ^ 2 * (e : ℝ) ^ 3 + 256 * (n : ℝ) ^ 4 * (C.card : ℝ) := by
      dsimp [p]; field_simp [ne_of_gt he_pos]; ring
    rw [hlhs, hrhs] at hmul
    -- Cancel `4 * n^2 > 0`! (Note `n > 0` since `e > 4n ≥ 0` and a graph on 0 vertices has 0 edges!)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      by_contra hn0
      have hnz : n = 0 := by
        have : (n : ℝ) = 0 := le_antisymm (le_of_not_gt hn0) (Nat.cast_nonneg n)
        exact_mod_cast this
      have hIsEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hnz
      have he0 : e = 0 := Finset.card_eq_zero.mpr (by
        ext x; simp only [Finset.notMem_empty, iff_false]
        induction x using Sym2.ind with | _ a _ => exact (hIsEmpty.false a).elim)
      rw [he0] at he_pos; simp at he_pos
    have h4n2 : 0 < 4 * (n : ℝ) ^ 2 := by positivity
    have hbound : (e : ℝ) ^ 3 ≤ 64 * (n : ℝ) ^ 2 * (C.card : ℝ) := by
      nlinarith
    have hnn : 0 ≤ 64 * (n : ℝ) ^ 3 := by positivity
    linarith

/-- Crossing Number Inequality for straight-line drawings (with no vertex on any open edge
and no adjacent edges crossing): `|E|^3 ≤ 64 |V|^2 cr + 64 |V|^3`. -/
theorem crossing_lemma_straight {V : Finset P2} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnv : ∀ u v w : V, G.Adj u v → (w : P2) ∉ openSeg u v)
    (hno_adj : ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → Disjoint (openSeg u v) (openSeg u w)) :
    let C : Finset (Sym2 (Sym2 V)) :=
      @Finset.filter (Sym2 (Sym2 V)) (fun c => ∃ a₁ b₁ a₂ b₂ : V,
        c = s(s(a₁, b₁), s(a₂, b₂)) ∧ G.Adj a₁ b₁ ∧ G.Adj a₂ b₂ ∧
        s(a₁, b₁) ≠ s(a₂, b₂) ∧ (openSeg a₁ b₁ ∩ openSeg a₂ b₂).Nonempty)
        (Classical.decPred _) Finset.univ
    (G.edgeFinset.card : ℝ) ^ 3 ≤ 64 * (V.card : ℝ) ^ 2 * (C.card : ℝ) + 64 * (V.card : ℝ) ^ 3 := by
  classical
  intro C
  have hVcard : Fintype.card V = V.card := Fintype.card_coe V
  rw [← hVcard]
  apply crossing_lemma_abstract G C
  · intro c hc
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨a₁, b₁, a₂, b₂, rfl, ha1, ha2, hne_s, hinter⟩
    have hne1 : a₁ ≠ b₁ := ha1.ne
    have hne2 : a₂ ≠ b₂ := ha2.ne
    have h12 : a₁ ≠ a₂ := by
      intro h; subst h
      have hb : b₁ ≠ b₂ := fun h => hne_s (by rw [h])
      exact Set.not_disjoint_iff_nonempty_inter.mpr hinter (hno_adj a₁ b₁ b₂ ha1 ha2 hb)
    have h13 : a₁ ≠ b₂ := by
      intro h; subst h
      have hb : b₁ ≠ a₂ := fun h => hne_s (by rw [h, Sym2.eq_swap])
      rw [openSeg_symm a₂ a₁] at hinter
      exact Set.not_disjoint_iff_nonempty_inter.mpr hinter (hno_adj a₁ b₁ a₂ ha1 ha2.symm hb)
    have h22 : b₁ ≠ a₂ := by
      intro h; subst h
      have ha : a₁ ≠ b₂ := fun h => hne_s (by rw [h, Sym2.eq_swap])
      rw [openSeg_symm a₁ b₁] at hinter
      exact Set.not_disjoint_iff_nonempty_inter.mpr hinter (hno_adj b₁ a₁ b₂ ha1.symm ha2 ha)
    have h23 : b₁ ≠ b₂ := by
      intro h; subst h
      have ha : a₁ ≠ a₂ := fun h => hne_s (by rw [h])
      rw [openSeg_symm a₁ b₁, openSeg_symm a₂ b₁] at hinter
      exact Set.not_disjoint_iff_nonempty_inter.mpr hinter (hno_adj b₁ a₁ a₂ ha1.symm ha2.symm ha)
    refine ⟨a₁, b₁, a₂, b₂, rfl, ha1, ha2, ?_⟩
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hne2]
    · simp [h22, h23]
    · simp [hne1, h12, h13]
  · -- Linear bound `e(S) ≤ 3 |S| + cr(S)` for every `S : Finset V`!
    intro S
    let E_S : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)
    let C_S : Finset (Sym2 (Sym2 V)) := C.filter (fun c => ∀ e ∈ c, ∀ v ∈ e, v ∈ S)
    -- Delete one edge from each crossing pair in `C_S` to get a crossing-free edge set `E_clean ⊆ E_S`!
    have hpick : ∀ c ∈ C_S, ∃ e ∈ E_S, e ∈ c := by
      intro c hc
      simp only [C_S, C, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rcases hc with ⟨⟨a₁, b₁, a₂, b₂, rfl, ha1, _, _, _⟩, hsub⟩
      refine ⟨s(a₁, b₁), ?_, Sym2.mem_mk_left _ _⟩
      simp only [E_S, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨ha1, hsub _ (Sym2.mem_mk_left _ _)⟩
    let delE : Finset (Sym2 V) := C_S.attach.image (fun c => (hpick c.1 c.2).choose)
    have hdel_card : delE.card ≤ C_S.card :=
      le_trans Finset.card_image_le (by rw [Finset.card_attach])
    let E_clean : Finset (Sym2 V) := E_S \ delE
    have hclean_card : E_S.card ≤ E_clean.card + C_S.card := by
      have h1 : (E_S \ delE).card + (E_S ∩ delE).card = E_S.card := Finset.card_sdiff_add_card_inter E_S delE
      have hle : (E_S ∩ delE).card ≤ delE.card := Finset.card_le_card Finset.inter_subset_right
      change E_S.card ≤ (E_S \ delE).card + C_S.card
      omega
    -- Build the straight-line planar graph `H` on `S_pts := S.image Subtype.val` with edge set `E_clean`!
    let S_pts : Finset P2 := S.image Subtype.val
    have hS_pts_card : S_pts.card = S.card :=
      Finset.card_image_of_injective S Subtype.val_injective
    let H : SimpleGraph S_pts :=
      { Adj := fun x y => ∃ u v : V, (u : P2) = x.1 ∧ (v : P2) = y.1 ∧ s(u, v) ∈ E_clean
        symm := ⟨by rintro x y ⟨u, v, hu, hv, hm⟩; exact ⟨v, u, hv, hu, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨by
          rintro x ⟨u, v, hu, hv, hm⟩
          have huv : u = v := Subtype.ext (hu.trans hv.symm)
          subst huv
          have hmem : s(u, u) ∈ G.edgeFinset := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).1
          exact (SimpleGraph.mem_edgeFinset.mp hmem).ne rfl⟩ }
    have hH_card : H.edgeFinset.card = E_clean.card := by
      refine Finset.card_bij (fun e _ => Sym2.map (fun x : S_pts => (⟨x.1, by
          rcases Finset.mem_image.mp x.2 with ⟨u, _, hux⟩; rw [← hux]; exact u.2⟩ : V)) e) ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeFinset] at he
          rcases he with ⟨u, v, hu, hv, hm⟩
          have hu' : (⟨x.1, by rcases Finset.mem_image.mp x.2 with ⟨u₀, _, hux⟩; rw [← hux]; exact u₀.2⟩ : V) = u :=
            Subtype.ext hu.symm
          have hv' : (⟨y.1, by rcases Finset.mem_image.mp y.2 with ⟨v₀, _, hvy⟩; rw [← hvy]; exact v₀.2⟩ : V) = v :=
            Subtype.ext hv.symm
          change s(⟨x.1, _⟩, ⟨y.1, _⟩) ∈ E_clean
          rwa [hu', hv']
      · intro e₁ _ e₂ _ heq
        apply Sym2.map.injective _ heq
        intro x y hxy
        exact Subtype.ext (congrArg (Subtype.val : V → P2) hxy)
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have heS : s(u, v) ∈ E_S := (Finset.mem_sdiff.mp he).1
          have hmemS := (Finset.mem_filter.mp heS).2
          have huS : u ∈ S := hmemS u (Sym2.mem_mk_left u v)
          have hvS : v ∈ S := hmemS v (Sym2.mem_mk_right u v)
          let x : S_pts := ⟨u.1, Finset.mem_image_of_mem Subtype.val huS⟩
          let y : S_pts := ⟨v.1, Finset.mem_image_of_mem Subtype.val hvS⟩
          refine ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr ⟨u, v, rfl, rfl, he⟩, ?_⟩
          rfl
    have hH_le : H.edgeFinset.card ≤ 3 * S_pts.card := by
      by_cases h3 : 3 ≤ S_pts.card
      · have hSP : StraightPlanar S_pts H := by
          constructor
          · rintro x y z ⟨u, v, hu, hv, hm⟩ hz
            have hGuv : G.Adj u v :=
              SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).1
            rcases Finset.mem_image.mp z.2 with ⟨w, _, hwz⟩
            rw [← hu, ← hv, ← hwz] at hz
            exact hnv u v w hGuv hz
          · rintro x₁ y₁ x₂ y₂ ⟨u₁, v₁, hu1, hv1, hm1⟩ ⟨u₂, v₂, hu2, hv2, hm2⟩ hne_xy
            rw [Set.disjoint_iff_inter_eq_empty]
            by_contra hne_emp
            have hinter : (openSeg u₁ v₁ ∩ openSeg u₂ v₂).Nonempty := by
              rw [hu1, hv1, hu2, hv2]; exact Set.nonempty_iff_ne_empty.mpr hne_emp
            have hne_uv : s(u₁, v₁) ≠ s(u₂, v₂) := by
              intro heq; apply hne_xy
              rw [Sym2.eq_iff] at heq ⊢
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨Subtype.ext (hu1.symm.trans hu2), Subtype.ext (hv1.symm.trans hv2)⟩
              · exact Or.inr ⟨Subtype.ext (hu1.symm.trans hv2), Subtype.ext (hv1.symm.trans hu2)⟩
            have hG1 : G.Adj u₁ v₁ :=
              SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm1).1).1
            have hG2 : G.Adj u₂ v₂ :=
              SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm2).1).1
            have hc_mem : s(s(u₁, v₁), s(u₂, v₂)) ∈ C_S := by
              simp only [C_S, C, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨⟨u₁, v₁, u₂, v₂, rfl, hG1, hG2, hne_uv, hinter⟩, ?_⟩
              intro e he v hv
              rw [Sym2.mem_iff] at he
              rcases he with rfl | rfl
              · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm1).1).2 v hv
              · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm2).1).2 v hv
            have hpicked_in_del : (hpick _ hc_mem).choose ∈ delE :=
              Finset.mem_image.mpr ⟨⟨_, hc_mem⟩, Finset.mem_attach _ _, rfl⟩
            have hpicked_mem := (hpick _ hc_mem).choose_spec.2
            rw [Sym2.mem_iff] at hpicked_mem
            rcases hpicked_mem with h1 | h2
            · exact (Finset.mem_sdiff.mp hm1).2 (h1 ▸ hpicked_in_del)
            · exact (Finset.mem_sdiff.mp hm2).2 (h2 ▸ hpicked_in_del)
        have := straightPlanar_edge_le hSP h3
        omega
      · -- `S_pts.card ≤ 2`: any simple graph on `≤ 2` vertices has `≤ 1 ≤ 3 * S_pts.card` edges!
        have hle_choose : H.edgeFinset.card ≤ S_pts.card.choose 2 := by
          have h1 := SimpleGraph.card_edgeFinset_le_card_choose_two (G := H)
          simpa [Fintype.card_coe] using h1
        have hch : S_pts.card.choose 2 ≤ 3 * S_pts.card := by
          have hlt2 : S_pts.card ≤ 2 := by omega
          interval_cases S_pts.card <;> decide
        omega
    have hnat : E_S.card ≤ 3 * S.card + C_S.card := by omega
    exact_mod_cast hnat

/-!
## Part 4: Szemerédi–Trotter Incidence Theorem, `k`-Rich Lines Bound, and Erdős Problem #1069
-/

/-- An affine line in `ℝ²`: `{p : P2 | a * p.1 + b * p.2 + c = 0}` with `(a, b) ≠ (0, 0)`. -/
def IsAffineLine (ℓ : Set P2) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ℓ = {p : P2 | a * p.1 + b * p.2 + c = 0}

/-- Number of point-line incidences `|{(p, ℓ) ∈ P × L | p ∈ ℓ}|`. -/
noncomputable def incidenceCount (P : Finset P2) (L : Finset (Set P2)) : ℕ :=
  (@Finset.filter (P2 × Set P2) (fun pl => pl.1 ∈ pl.2) (Classical.decPred _) (P ×ˢ L)).card

/-- Two distinct affine lines intersect in at most one point. -/
lemma affineLine_inter_unique {ℓ₁ ℓ₂ : Set P2} (h1 : IsAffineLine ℓ₁) (h2 : IsAffineLine ℓ₂)
    (hne : ℓ₁ ≠ ℓ₂) {p q : P2} (hp1 : p ∈ ℓ₁) (hp2 : p ∈ ℓ₂) (hq1 : q ∈ ℓ₁) (hq2 : q ∈ ℓ₂) :
    p = q := by
  by_contra hpq
  rcases h1 with ⟨a₁, b₁, c₁, hab1, rfl⟩
  rcases h2 with ⟨a₂, b₂, c₂, hab2, rfl⟩
  change a₁ * p.1 + b₁ * p.2 + c₁ = 0 at hp1
  change a₂ * p.1 + b₂ * p.2 + c₂ = 0 at hp2
  change a₁ * q.1 + b₁ * q.2 + c₁ = 0 at hq1
  change a₂ * q.1 + b₂ * q.2 + c₂ = 0 at hq2
  have hd1 : a₁ * (q.1 - p.1) + b₁ * (q.2 - p.2) = 0 := by linarith
  have hd2 : a₂ * (q.1 - p.1) + b₂ * (q.2 - p.2) = 0 := by linarith
  -- Determinant `a₁ * b₂ - a₂ * b₁ = 0` since `(q.1 - p.1, q.2 - p.2) ≠ (0, 0)`!
  have hdet : a₁ * b₂ - a₂ * b₁ = 0 := by
    have hmul1 : (a₁ * b₂ - a₂ * b₁) * (q.1 - p.1) = 0 := by
      linear_combination b₂ * hd1 - b₁ * hd2
    have hmul2 : (a₁ * b₂ - a₂ * b₁) * (q.2 - p.2) = 0 := by
      linear_combination -a₂ * hd1 + a₁ * hd2
    by_cases hx : q.1 - p.1 = 0
    · have hy : q.2 - p.2 ≠ 0 := by
        intro hy; apply hpq; ext <;> linarith
      exact (mul_eq_zero.mp hmul2).resolve_right hy
    · exact (mul_eq_zero.mp hmul1).resolve_right hx
  -- Hence the two lines are identical, contradicting `hne`!
  apply hne; ext r
  change a₁ * r.1 + b₁ * r.2 + c₁ = 0 ↔ a₂ * r.1 + b₂ * r.2 + c₂ = 0
  rcases hab1 with ha1 | hb1
  · have ha2 : a₂ ≠ 0 := by
      intro ha2; rw [ha2, zero_mul, sub_zero] at hdet
      have hb2 : b₂ = 0 := (mul_eq_zero.mp hdet).resolve_left ha1
      rcases hab2 with h | h <;> exact h (by assumption)
    constructor <;> intro hr
    · have h1 : a₁ * (a₂ * r.1 + b₂ * r.2 + c₂) = a₂ * (a₁ * r.1 + b₁ * r.2 + c₁) := by
        linear_combination (r.2 - p.2) * hdet + a₁ * hp2 - a₂ * hp1
      rw [hr, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left ha1
    · have h1 : a₂ * (a₁ * r.1 + b₁ * r.2 + c₁) = a₁ * (a₂ * r.1 + b₂ * r.2 + c₂) := by
        linear_combination -(r.2 - p.2) * hdet + a₂ * hp1 - a₁ * hp2
      rw [hr, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left ha2
  · have hb2 : b₂ ≠ 0 := by
      intro hb2; rw [hb2, mul_zero, zero_sub, neg_eq_zero] at hdet
      have ha2 : a₂ = 0 := (mul_eq_zero.mp hdet).resolve_right hb1
      rcases hab2 with h | h <;> exact h (by assumption)
    constructor <;> intro hr
    · have h1 : b₁ * (a₂ * r.1 + b₂ * r.2 + c₂) = b₂ * (a₁ * r.1 + b₁ * r.2 + c₁) := by
        linear_combination -(r.1 - p.1) * hdet + b₁ * hp2 - b₂ * hp1
      rw [hr, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hb1
    · have h1 : b₂ * (a₁ * r.1 + b₁ * r.2 + c₁) = b₁ * (a₂ * r.1 + b₂ * r.2 + c₂) := by
        linear_combination (r.1 - p.1) * hdet + b₂ * hp1 - b₁ * hp2
      rw [hr, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hb2

/-- Every point of `openSeg p q` lies on any affine line containing `p` and `q`. -/
lemma openSeg_subset_affineLine {ℓ : Set P2} (hℓ : IsAffineLine ℓ) {p q : P2}
    (hp : p ∈ ℓ) (hq : q ∈ ℓ) : openSeg p q ⊆ ℓ := by
  rcases hℓ with ⟨a, b, c, _, rfl⟩
  change a * p.1 + b * p.2 + c = 0 at hp
  change a * q.1 + b * q.2 + c = 0 at hq
  rintro r ⟨t, _, _, rfl⟩
  change a * ((1 - t) * p.1 + t * q.1) + b * ((1 - t) * p.2 + t * q.2) + c = 0
  linear_combination (1 - t) * hp + t * hq

lemma rpow_two_thirds_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = x ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma cube_le_two_thirds_add {e n m : ℝ} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (h : e ^ 3 ≤ 64 * n ^ 2 * m ^ 2 + 64 * n ^ 3) :
    e ≤ 4 * (n * m) ^ ((2 : ℝ) / 3) + 4 * n := by
  set X : ℝ := 4 * (n * m) ^ ((2 : ℝ) / 3)
  set Y : ℝ := 4 * n
  have hX_nn : 0 ≤ X := mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg hn hm) _)
  have hY_nn : 0 ≤ Y := mul_nonneg (by norm_num) hn
  have hX3 : X ^ 3 = 64 * n ^ 2 * m ^ 2 := by
    dsimp [X]; rw [mul_pow, rpow_two_thirds_cube (mul_nonneg hn hm)]; ring
  have hY3 : Y ^ 3 = 64 * n ^ 3 := by dsimp [Y]; ring
  have hcub : e ^ 3 ≤ (X + Y) ^ 3 := by
    have hexp : (X + Y) ^ 3 = X ^ 3 + Y ^ 3 + 3 * X ^ 2 * Y + 3 * X * Y ^ 2 := by ring
    have hnn1 : 0 ≤ 3 * X ^ 2 * Y := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg X)) hY_nn
    have hnn2 : 0 ≤ 3 * X * Y ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hX_nn) (sq_nonneg Y)
    linarith
  by_contra hgt; push Not at hgt
  have hlt3 : (X + Y) ^ 3 < e ^ 3 := pow_lt_pow_left₀ hgt (by linarith) (by norm_num)
  linarith

/-- **Szemerédi–Trotter Incidence Theorem (`[SzTr83]`, `[Sz97]`):**
For any finite set `P` of points and finite set `L` of affine lines in `ℝ²`,
`I(P, L) ≤ 4 * (|P| * |L|)^(2/3) + 4 * |P| + |L|`. -/
theorem szemeredi_trotter (P : Finset P2) (L : Finset (Set P2))
    (hL : ∀ ℓ ∈ L, IsAffineLine ℓ) :
    (incidenceCount P L : ℝ) ≤
      4 * ((P.card : ℝ) * (L.card : ℝ)) ^ ((2 : ℝ) / 3) + 4 * (P.card : ℝ) + (L.card : ℝ) := by
  classical
  -- Step 1: For each line `ℓ ∈ L`, choose a linear coordinate `coord ℓ : P2 → ℝ` strictly injective on `ℓ`!
  have hex_coord : ∀ ℓ : Set P2, ℓ ∈ L →
      ∃ (dir : P2), dir ≠ (0, 0) ∧
        (∀ p q : P2, p ∈ ℓ → q ∈ ℓ → dot2 dir p = dot2 dir q → p = q) := by
    intro ℓ hℓ
    rcases hL ℓ hℓ with ⟨a, b, c, hab, rfl⟩
    refine ⟨(-b, a), ?_, ?_⟩
    · intro h; rcases hab with ha | hb
      · exact ha (congrArg Prod.snd h)
      · exact hb (by linarith [congrArg Prod.fst h])
    · intro p q hp hq hdot
      change a * p.1 + b * p.2 + c = 0 at hp
      change a * q.1 + b * q.2 + c = 0 at hq
      unfold dot2 at hdot
      have hd1 : a * (p.1 - q.1) + b * (p.2 - q.2) = 0 := by linarith
      have hd2 : -b * (p.1 - q.1) + a * (p.2 - q.2) = 0 := by linarith
      have hsq : a ^ 2 + b ^ 2 ≠ 0 := by
        rcases hab with ha | hb
        · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
        · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
      have hx : (a ^ 2 + b ^ 2) * (p.1 - q.1) = 0 := by linear_combination a * hd1 - b * hd2
      have hy : (a ^ 2 + b ^ 2) * (p.2 - q.2) = 0 := by linear_combination b * hd1 + a * hd2
      ext
      · linarith [(mul_eq_zero.mp hx).resolve_left hsq]
      · linarith [(mul_eq_zero.mp hy).resolve_left hsq]
  -- Define consecutive pairs along `ℓ ∈ L`:
  -- `isConsec ℓ u v` means `u, v ∈ P`, `u ≠ v`, `u ∈ ℓ`, `v ∈ ℓ`, and NO `w ∈ P ∩ ℓ` lies strictly
  -- between `u` and `v` on `openSeg u v`!
  let isConsec : Set P2 → P → P → Prop := fun ℓ u v =>
    ℓ ∈ L ∧ (u : P2) ∈ ℓ ∧ (v : P2) ∈ ℓ ∧ u ≠ v ∧ ∀ w : P, (w : P2) ∉ openSeg u v
  -- Notice `isConsec ℓ u v` is symmetric in `u, v`!
  have hconsec_symm : ∀ ℓ u v, isConsec ℓ u v → isConsec ℓ v u := by
    rintro ℓ u v ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h3, h2, h4.symm, fun w hw => h5 w (by rwa [openSeg_symm])⟩
  -- Define the incidence graph `G` on `P`:
  let G : SimpleGraph P :=
    { Adj := fun u v => ∃ ℓ ∈ L, isConsec ℓ u v
      symm := ⟨fun u v ⟨ℓ, hℓ, hc⟩ => ⟨ℓ, hℓ, hconsec_symm ℓ u v hc⟩⟩
      loopless := ⟨fun u ⟨_, _, hc⟩ => hc.2.2.2.1 rfl⟩ }
  -- Key Property 1: Every edge `{u, v}` of `G` belongs to a UNIQUE line `ℓ ∈ L`!
  have huniq_line : ∀ u v : P, ∀ ℓ₁ ℓ₂ : Set P2,
      isConsec ℓ₁ u v → isConsec ℓ₂ u v → ℓ₁ = ℓ₂ := by
    intro u v ℓ₁ ℓ₂ hc1 hc2
    by_contra hne
    exact hc1.2.2.2.1 (Subtype.ext (affineLine_inter_unique (hL ℓ₁ hc1.1) (hL ℓ₂ hc2.1) hne
      hc1.2.1 hc2.2.1 hc1.2.2.1 hc2.2.2.1))
  -- Key Property 2: On each line `ℓ ∈ L`, `P ∩ ℓ` has `k_ℓ` points and gives `k_ℓ - 1` edges (when `k_ℓ ≥ 1`),
  -- and edges from the SAME line `ℓ` have pairwise disjoint open segments!
  have hline_edges : ∀ ℓ ∈ L,
      let Eℓ : Finset (Sym2 P) := G.edgeFinset.filter (fun e => ∃ u v : P, e = s(u, v) ∧ isConsec ℓ u v)
      (P.filter (fun p => p ∈ ℓ)).card ≤ Eℓ.card + 1 ∧
      ∀ u₁ v₁ u₂ v₂ : P, isConsec ℓ u₁ v₁ → isConsec ℓ u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
        Disjoint (openSeg u₁ v₁) (openSeg u₂ v₂) := by
    intro ℓ hℓ
    obtain ⟨dir, _, hdir_inj⟩ := hex_coord ℓ hℓ
    let Pℓ : Finset P := Finset.univ.filter (fun u : P => (u : P2) ∈ ℓ)
    have hPℓ_card : Pℓ.card = (P.filter (fun p => p ∈ ℓ)).card := by
      refine Finset.card_bij (fun u _ => (u : P2)) ?_ ?_ ?_
      · intro u hu; simp only [Pℓ, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact Finset.mem_filter.mpr ⟨u.2, hu⟩
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
      · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpP, hpℓ⟩
        exact ⟨⟨p, hpP⟩, by simp [Pℓ, hpℓ], rfl⟩
    let coords : Finset ℝ := Pℓ.image (fun u : P => dot2 dir u)
    have hcoords_card : coords.card = Pℓ.card := by
      dsimp [coords]
      refine Finset.card_image_of_injOn (fun (u₁ : P) hu₁ (u₂ : P) hu₂ heq => ?_)
      simp only [Finset.mem_coe, Pℓ, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      exact Subtype.ext (hdir_inj u₁ u₂ hu₁ hu₂ heq)
    -- Helper: for `u, v ∈ Pℓ`, `w ∈ openSeg u v ↔ dot2 dir w` lies strictly between `dot2 dir u` and `dot2 dir v` (when `w ∈ ℓ`)!
    have hbetween : ∀ u v : P, (u : P2) ∈ ℓ → (v : P2) ∈ ℓ → u ≠ v →
        ∀ q : P2, q ∈ ℓ →
        (q ∈ openSeg u v ↔
          (dot2 dir u < dot2 dir q ∧ dot2 dir q < dot2 dir v) ∨
          (dot2 dir v < dot2 dir q ∧ dot2 dir q < dot2 dir u)) := by
      intro u v hu hv huv q hq
      have hduv : dot2 dir u ≠ dot2 dir v := fun h => huv (Subtype.ext (hdir_inj u v hu hv h))
      constructor
      · rintro ⟨t, ht0, ht1, rfl⟩
        have hdot : dot2 dir ((1 - t) * u.1.1 + t * v.1.1, (1 - t) * u.1.2 + t * v.1.2) =
            (1 - t) * dot2 dir u + t * dot2 dir v := by unfold dot2; ring
        rw [hdot]
        rcases lt_or_gt_of_ne hduv with hlt | hgt
        · left; constructor <;> nlinarith
        · right; constructor <;> nlinarith
      · intro hbt
        set t : ℝ := (dot2 dir q - dot2 dir u) / (dot2 dir v - dot2 dir u)
        have ht0 : 0 < t := by
          dsimp [t]; rcases hbt with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact div_pos (by linarith) (by linarith)
          · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
        have ht1 : t < 1 := by
          dsimp [t]; rcases hbt with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [div_lt_one (by linarith)]; linarith
          · rw [div_lt_one_of_neg (by linarith)]; linarith
        set q' : P2 := ((1 - t) * u.1.1 + t * v.1.1, (1 - t) * u.1.2 + t * v.1.2)
        have hq'_ℓ : q' ∈ ℓ := openSeg_subset_affineLine (hL ℓ hℓ) hu hv ⟨t, ht0, ht1, rfl⟩
        have hq'_dot : dot2 dir q' = dot2 dir q := by
          have : dot2 dir q' = (1 - t) * dot2 dir u + t * dot2 dir v := by dsimp [q']; unfold dot2; ring
          rw [this]; dsimp [t]
          have hne : dot2 dir v - dot2 dir u ≠ 0 := sub_ne_zero.mpr hduv.symm
          field_simp [hne]; ring
        have hqq' : q = q' := hdir_inj q q' hq hq'_ℓ hq'_dot.symm
        exact ⟨t, ht0, ht1, hqq'⟩
    constructor
    · -- Show `Pℓ.card ≤ Eℓ.card + 1`!
      rw [← hPℓ_card]
      by_cases hk : Pℓ.card ≤ 1
      · omega
      · push Not at hk
        set k := Pℓ.card
        let emb : Fin k ↪o ℝ := coords.orderEmbOfFin hcoords_card
        have hex_pt : ∀ i : Fin k, ∃ u : P, u ∈ Pℓ ∧ dot2 dir u = emb i := fun i =>
          Finset.mem_image.mp (Finset.orderEmbOfFin_mem coords hcoords_card i)
        choose g hg_mem hg_dot using hex_pt
        have hg_ℓ : ∀ i : Fin k, (g i : P2) ∈ ℓ := fun i =>
          (Finset.mem_filter.mp (hg_mem i)).2
        have hg_inj : Function.Injective g := fun i j heq =>
          emb.injective (by rw [← hg_dot i, ← hg_dot j, heq])
        -- Map `i : Fin (k - 1)` to `s(g ⟨i, _⟩, g ⟨i + 1, _⟩) ∈ Eℓ`!
        let Eℓ : Finset (Sym2 P) := G.edgeFinset.filter (fun e => ∃ u v : P, e = s(u, v) ∧ isConsec ℓ u v)
        have hmap_card : (Finset.univ : Finset (Fin (k - 1))).card ≤ Eℓ.card := by
          refine Finset.card_le_card_of_injOn
            (fun i : Fin (k - 1) => s(g ⟨i.1, by omega⟩, g ⟨i.1 + 1, by omega⟩)) ?_ ?_
          · intro i _
            have hcon : isConsec ℓ (g ⟨i.1, by omega⟩) (g ⟨i.1 + 1, by omega⟩) := by
              refine ⟨hℓ, hg_ℓ _, hg_ℓ _, fun h => by
                have := congrArg Fin.val (hg_inj h); dsimp at this; omega, ?_⟩
              intro w hw
              have hwℓ : (w : P2) ∈ ℓ :=
                openSeg_subset_affineLine (hL ℓ hℓ) (hg_ℓ _) (hg_ℓ _) hw
              have hwPℓ : w ∈ Pℓ := by simp [Pℓ, hwℓ]
              have hmem_c : dot2 dir w ∈ coords := Finset.mem_image_of_mem _ hwPℓ
              have hrange : Set.range emb = (coords : Set ℝ) := Finset.range_orderEmbOfFin coords hcoords_card
              rcases (hrange.symm ▸ hmem_c : dot2 dir w ∈ Set.range emb) with ⟨j, hj⟩
              have hbt := (hbetween _ _ (hg_ℓ _) (hg_ℓ _) (fun h => by
                have := congrArg Fin.val (hg_inj h); dsimp at this; omega) w hwℓ).mp hw
              rw [hg_dot, hg_dot, ← hj] at hbt
              have hlt1 : emb ⟨i.1, by omega⟩ < emb ⟨i.1 + 1, by omega⟩ :=
                emb.strictMono (by change i.1 < i.1 + 1; omega)
              rcases hbt with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · have h1 : (⟨i.1, by omega⟩ : Fin k) < j := emb.lt_iff_lt.mp ha
                have h2 : j < (⟨i.1 + 1, by omega⟩ : Fin k) := emb.lt_iff_lt.mp hb
                change i.1 < j.1 at h1; change j.1 < i.1 + 1 at h2; omega
              · linarith
            simp only [Finset.mem_coe, Eℓ, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
            exact ⟨⟨ℓ, hℓ, hcon⟩, _, _, rfl, hcon⟩
          · intro i _ j _ heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · have hval : (⟨i.1, by omega⟩ : Fin k).1 = (⟨j.1, by omega⟩ : Fin k).1 :=
                congrArg Fin.val (hg_inj h1)
              exact Fin.ext hval
            · have h1' := congrArg Fin.val (hg_inj h1)
              have h2' := congrArg Fin.val (hg_inj h2)
              dsimp at h1' h2'; omega
        rw [Finset.card_univ, Fintype.card_fin] at hmap_card
        dsimp [Eℓ] at hmap_card
        omega
    · -- Show two distinct consecutive edges on the SAME line `ℓ` have disjoint open segments!
      intro u₁ v₁ u₂ v₂ hc1 hc2 hne_s
      rw [Set.disjoint_left]
      intro q hq1 hq2
      have hqℓ : q ∈ ℓ := openSeg_subset_affineLine (hL ℓ hℓ) hc1.2.1 hc1.2.2.1 hq1
      have hb1 := (hbetween u₁ v₁ hc1.2.1 hc1.2.2.1 hc1.2.2.2.1 q hqℓ).mp hq1
      have hb2 := (hbetween u₂ v₂ hc2.2.1 hc2.2.2.1 hc2.2.2.2.1 q hqℓ).mp hq2
      -- Look at the min/max `dot2 dir` of `{u₁, v₁}` and `{u₂, v₂}`: overlapping open intervals
      -- either share an endpoint inside the other's open interval (contradicting `isConsec`), or are equal!
      have hno_in : ∀ (a b w : P), isConsec ℓ a b → (w : P2) ∈ ℓ →
          ¬ (dot2 dir a < dot2 dir w ∧ dot2 dir w < dot2 dir b) := by
        intro a b w hc hwℓ hlt
        exact hc.2.2.2.2 w ((hbetween a b hc.2.1 hc.2.2.1 hc.2.2.2.1 w hwℓ).mpr (Or.inl hlt))
      have hno_in' : ∀ (a b w : P), isConsec ℓ a b → (w : P2) ∈ ℓ →
          ¬ (dot2 dir b < dot2 dir w ∧ dot2 dir w < dot2 dir a) := by
        intro a b w hc hwℓ hlt
        exact hc.2.2.2.2 w ((hbetween a b hc.2.1 hc.2.2.1 hc.2.2.2.1 w hwℓ).mpr (Or.inr hlt))
      -- Helper for ordered open intervals `(a₁, b₁)` and `(a₂, b₂)`:
      have hord : ∀ (a₁ b₁ a₂ b₂ : P), isConsec ℓ a₁ b₁ → isConsec ℓ a₂ b₂ →
          s(a₁, b₁) ≠ s(a₂, b₂) →
          dot2 dir a₁ < dot2 dir q → dot2 dir q < dot2 dir b₁ →
          dot2 dir a₂ < dot2 dir q → dot2 dir q < dot2 dir b₂ → False := by
        intro a₁ b₁ a₂ b₂ hca hcb hne_ab h1 h2 h3 h4
        rcases lt_trichotomy (dot2 dir a₁) (dot2 dir a₂) with hlt | heq | hgt
        · exact hno_in a₁ b₁ a₂ hca hcb.2.1 ⟨hlt, by linarith⟩
        · have ha_eq : a₁ = a₂ := Subtype.ext (hdir_inj a₁ a₂ hca.2.1 hcb.2.1 heq)
          rcases lt_trichotomy (dot2 dir b₁) (dot2 dir b₂) with hltb | heqb | hgtb
          · exact hno_in a₂ b₂ b₁ hcb hca.2.2.1 ⟨by linarith, hltb⟩
          · have hb_eq : b₁ = b₂ := Subtype.ext (hdir_inj b₁ b₂ hca.2.2.1 hcb.2.2.1 heqb)
            exact hne_ab (by rw [ha_eq, hb_eq])
          · exact hno_in a₁ b₁ b₂ hca hcb.2.2.1 ⟨by linarith, hgtb⟩
        · exact hno_in a₂ b₂ a₁ hcb hca.2.1 ⟨hgt, by linarith⟩
      rcases hb1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hb2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hord u₁ v₁ u₂ v₂ hc1 hc2 hne_s h1 h2 h3 h4
      · exact hord u₁ v₁ v₂ u₂ hc1 (hconsec_symm ℓ u₂ v₂ hc2)
          (by intro h; rw [Sym2.eq_iff] at h; exact hne_s (Sym2.eq_iff.mpr (by tauto))) h1 h2 h3 h4
      · exact hord v₁ u₁ u₂ v₂ (hconsec_symm ℓ u₁ v₁ hc1) hc2
          (by intro h; rw [Sym2.eq_iff] at h; exact hne_s (Sym2.eq_iff.mpr (by tauto))) h1 h2 h3 h4
      · exact hord v₁ u₁ v₂ u₂ (hconsec_symm ℓ u₁ v₁ hc1) (hconsec_symm ℓ u₂ v₂ hc2)
          (by intro h; rw [Sym2.eq_iff] at h; exact hne_s (Sym2.eq_iff.mpr (by tauto))) h1 h2 h3 h4
  -- Step 2: Bound `incidenceCount P L ≤ G.edgeFinset.card + L.card`!
  have hinc_le : incidenceCount P L ≤ G.edgeFinset.card + L.card := by
    have hsum_inc : incidenceCount P L = ∑ ℓ ∈ L, (P.filter (fun p => p ∈ ℓ)).card := by
      unfold incidenceCount
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := L)
        (fun pl hpl => (Finset.mem_product.mp (Finset.mem_filter.mp hpl).1).2)]
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      refine Finset.card_bij (fun pl _ => pl.1) ?_ ?_ ?_
      · intro pl hpl
        simp only [Finset.mem_filter, Finset.mem_product] at hpl
        exact Finset.mem_filter.mpr ⟨hpl.1.1.1, hpl.2 ▸ hpl.1.2⟩
      · intro pl₁ h1 pl₂ h2 heq
        simp only [Finset.mem_filter] at h1 h2
        exact Prod.ext heq (h1.2.trans h2.2.symm)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hpℓ⟩
        exact ⟨(p, ℓ), by simp [Finset.mem_filter, Finset.mem_product, hpP, hℓ, hpℓ], rfl⟩
    let EOf : Set P2 → Finset (Sym2 P) :=
      fun ℓ => G.edgeFinset.filter (fun e => ∃ u v : P, e = s(u, v) ∧ isConsec ℓ u v)
    have hdisj_E : (L : Set (Set P2)).PairwiseDisjoint EOf := by
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      rcases (Finset.mem_filter.mp he1).2 with ⟨u₁, v₁, he_eq, hc1⟩
      rcases (Finset.mem_filter.mp he2).2 with ⟨u₂, v₂, he_eq2, hc2⟩
      have hsame : s(u₁, v₁) = s(u₂, v₂) := he_eq.symm.trans he_eq2
      rw [Sym2.eq_iff] at hsame
      rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne (huniq_line u₁ v₁ ℓ₁ ℓ₂ hc1 hc2)
      · exact hne (huniq_line u₁ v₁ ℓ₁ ℓ₂ hc1 (hconsec_symm ℓ₂ v₁ u₁ hc2))
    have hsum_E : (∑ ℓ ∈ L, (EOf ℓ).card) ≤ G.edgeFinset.card := by
      rw [← Finset.card_biUnion hdisj_E]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun ℓ _ => Finset.filter_subset _ _))
    have hstep : ∑ ℓ ∈ L, (P.filter (fun p => p ∈ ℓ)).card ≤ ∑ ℓ ∈ L, ((EOf ℓ).card + 1) :=
      Finset.sum_le_sum (fun ℓ hℓ => (hline_edges ℓ hℓ).1)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hstep
    omega
  -- Step 3: Verify hypotheses of `crossing_lemma_straight` and bound `C.card ≤ L.card ^ 2`!
  have hnv : ∀ u v w : P, G.Adj u v → (w : P2) ∉ openSeg u v := by
    rintro u v w ⟨ℓ, _, hc⟩; exact hc.2.2.2.2 w
  have hno_adj : ∀ u v w : P, G.Adj u v → G.Adj u w → v ≠ w →
      Disjoint (openSeg u v) (openSeg u w) := by
    rintro u v w ⟨ℓ₁, hℓ₁, hc1⟩ ⟨ℓ₂, hℓ₂, hc2⟩ hvw
    by_cases heq : ℓ₁ = ℓ₂
    · subst heq
      have hne_s : s(u, v) ≠ s(u, w) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩
        · exact hvw rfl
        · exact hc2.2.2.2.1 h1
      exact (hline_edges ℓ₁ hℓ₁).2 u v u w hc1 hc2 hne_s
    · rw [Set.disjoint_left]
      intro q hq1 hq2
      have hqℓ1 : q ∈ ℓ₁ := openSeg_subset_affineLine (hL ℓ₁ hℓ₁) hc1.2.1 hc1.2.2.1 hq1
      have hqℓ2 : q ∈ ℓ₂ := openSeg_subset_affineLine (hL ℓ₂ hℓ₂) hc2.2.1 hc2.2.2.1 hq2
      have hqu : q = u := affineLine_inter_unique (hL ℓ₁ hℓ₁) (hL ℓ₂ hℓ₂) heq
        hqℓ1 hqℓ2 hc1.2.1 hc2.2.1
      rw [hqu] at hq1
      exact hc1.2.2.2.2 u hq1
  have hcr := crossing_lemma_straight G hnv hno_adj
  dsimp only at hcr
  set C : Finset (Sym2 (Sym2 P)) :=
    @Finset.filter (Sym2 (Sym2 P)) (fun c => ∃ a₁ b₁ a₂ b₂ : P,
      c = s(s(a₁, b₁), s(a₂, b₂)) ∧ G.Adj a₁ b₁ ∧ G.Adj a₂ b₂ ∧
      s(a₁, b₁) ≠ s(a₂, b₂) ∧ (openSeg a₁ b₁ ∩ openSeg a₂ b₂).Nonempty)
      (Classical.decPred _) Finset.univ
  -- Bound `C.card ≤ L.card ^ 2` by injecting `C` into `L ×ˢ L` (sending each crossing `{e₁, e₂}` to its pair of lines `(ℓ₁, ℓ₂)`)!
  have hC_le : C.card ≤ L.card ^ 2 := by
    have hline_of_edge : ∀ e ∈ G.edgeFinset, ∃ ℓ ∈ L, ∃ u v : P, e = s(u, v) ∧ isConsec ℓ u v := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        rcases SimpleGraph.mem_edgeFinset.mp he with ⟨ℓ, hℓ, hc⟩
        exact ⟨ℓ, hℓ, u, v, rfl, hc⟩
    -- Map each `c ∈ C` to `(ℓ₁, ℓ₂) ∈ L ×ˢ L` (the lines of the two crossing edges of `c`)!
    have hex_pair : ∀ c ∈ C, ∃ p : Set P2 × Set P2, p ∈ L ×ˢ L ∧
        ∃ a₁ b₁ a₂ b₂ : P, c = s(s(a₁, b₁), s(a₂, b₂)) ∧
          isConsec p.1 a₁ b₁ ∧ isConsec p.2 a₂ b₂ ∧ p.1 ≠ p.2 ∧
          (openSeg a₁ b₁ ∩ openSeg a₂ b₂).Nonempty := by
      intro c hc
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rcases hc with ⟨a₁, b₁, a₂, b₂, rfl, ⟨ℓ₁, hℓ₁, hc1⟩, ⟨ℓ₂, hℓ₂, hc2⟩, hne_s, hinter⟩
      have hne_ℓ : ℓ₁ ≠ ℓ₂ := by
        intro heq; subst heq
        exact Set.not_disjoint_iff_nonempty_inter.mpr hinter
          ((hline_edges ℓ₁ hℓ₁).2 a₁ b₁ a₂ b₂ hc1 hc2 hne_s)
      exact ⟨(ℓ₁, ℓ₂), Finset.mem_product.mpr ⟨hℓ₁, hℓ₂⟩, a₁, b₁, a₂, b₂, rfl, hc1, hc2, hne_ℓ, hinter⟩
    have hcard_inj : C.card ≤ (L ×ˢ L).card := by
      have hmap : C.attach.card ≤ (L ×ˢ L).card := by
        refine Finset.card_le_card_of_injOn (fun c : {x // x ∈ C} => (hex_pair c.1 c.2).choose) ?_ ?_
        · intro c _; exact Finset.mem_coe.mpr (hex_pair c.1 c.2).choose_spec.1
        · intro c₁ _ c₂ _ heq
          rcases (hex_pair c₁.1 c₁.2).choose_spec.2 with ⟨a₁, b₁, a₂, b₂, hc1_eq, hcon1, hcon2, hne_ℓ, ⟨q1, hq1a, hq1b⟩⟩
          rcases (hex_pair c₂.1 c₂.2).choose_spec.2 with ⟨a₃, b₃, a₄, b₄, hc2_eq, hcon3, hcon4, _, ⟨q2, hq2a, hq2b⟩⟩
          set p := (hex_pair c₁.1 c₁.2).choose
          dsimp only at heq
          rw [← heq] at hcon3 hcon4
          -- Both `q1` and `q2` lie in `p.1 ∩ p.2`, so `q1 = q2`!
          have hq_eq : q1 = q2 := affineLine_inter_unique (hL p.1 hcon1.1) (hL p.2 hcon2.1) hne_ℓ
            (openSeg_subset_affineLine (hL p.1 hcon1.1) hcon1.2.1 hcon1.2.2.1 hq1a)
            (openSeg_subset_affineLine (hL p.2 hcon2.1) hcon2.2.1 hcon2.2.2.1 hq1b)
            (openSeg_subset_affineLine (hL p.1 hcon3.1) hcon3.2.1 hcon3.2.2.1 hq2a)
            (openSeg_subset_affineLine (hL p.2 hcon4.1) hcon4.2.1 hcon4.2.2.1 hq2b)
          -- Hence `openSeg a₁ b₁` and `openSeg a₃ b₃` (both on `p.1`) share `q1 = q2`, so `s(a₁, b₁) = s(a₃, b₃)`!
          have he13 : s(a₁, b₁) = s(a₃, b₃) := by
            by_contra hne
            exact Set.disjoint_left.mp ((hline_edges p.1 hcon1.1).2 a₁ b₁ a₃ b₃ hcon1 hcon3 hne)
              hq1a (hq_eq ▸ hq2a)
          have he24 : s(a₂, b₂) = s(a₄, b₄) := by
            by_contra hne
            exact Set.disjoint_left.mp ((hline_edges p.2 hcon2.1).2 a₂ b₂ a₄ b₄ hcon2 hcon4 hne)
              hq1b (hq_eq ▸ hq2b)
          exact Subtype.ext (by rw [hc1_eq, hc2_eq, he13, he24])
      rwa [Finset.card_attach] at hmap
    simpa [Finset.card_product, sq] using hcard_inj
  -- Step 4: Combine `e^3 ≤ 64 n^2 m^2 + 64 n^3` into `e ≤ 4 (n m)^(2/3) + 4 n`!
  have hcr_m : (G.edgeFinset.card : ℝ) ^ 3 ≤
      64 * (P.card : ℝ) ^ 2 * (L.card : ℝ) ^ 2 + 64 * (P.card : ℝ) ^ 3 := by
    have hCr : (C.card : ℝ) ≤ (L.card : ℝ) ^ 2 := by exact_mod_cast hC_le
    nlinarith [sq_nonneg (P.card : ℝ)]
  have he_bound : (G.edgeFinset.card : ℝ) ≤
      4 * ((P.card : ℝ) * (L.card : ℝ)) ^ ((2 : ℝ) / 3) + 4 * (P.card : ℝ) :=
    cube_le_two_thirds_add (Nat.cast_nonneg _) (Nat.cast_nonneg _) hcr_m
  have hinc_r : (incidenceCount P L : ℝ) ≤ (G.edgeFinset.card : ℝ) + (L.card : ℝ) := by
    exact_mod_cast hinc_le
  linarith

open Classical in
/-- **`k`-Rich Lines Bound (`[SzTr83]`, `[Sz97]`):**
For any finite set `P` of `n` points in `ℝ²` and any `k ≥ 2`, the number of affine lines containing
at least `k` points of `P` is at most `4096 * n² / k³ + 16 * n / k`. -/
theorem rich_lines_bound (P : Finset P2) (L : Finset (Set P2)) (k : ℕ)
    (hk : 2 ≤ k) (hL : ∀ ℓ ∈ L, IsAffineLine ℓ)
    (hrich : ∀ ℓ ∈ L, k ≤ (P.filter (fun p => p ∈ ℓ)).card) :
    (L.card : ℝ) ≤ 4096 * (P.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + 16 * (P.card : ℝ) / (k : ℝ) := by
  classical
  have hst := szemeredi_trotter P L hL
  -- Lower bound `k * L.card ≤ incidenceCount P L`:
  have hinc_ge : k * L.card ≤ incidenceCount P L := by
    have hsum_inc : incidenceCount P L = ∑ ℓ ∈ L, (P.filter (fun p => p ∈ ℓ)).card := by
      unfold incidenceCount
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := L)
        (fun pl hpl => (Finset.mem_product.mp (Finset.mem_filter.mp hpl).1).2)]
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      refine Finset.card_bij (fun pl _ => pl.1) ?_ ?_ ?_
      · intro pl hpl
        simp only [Finset.mem_filter, Finset.mem_product] at hpl
        exact Finset.mem_filter.mpr ⟨hpl.1.1.1, hpl.2 ▸ hpl.1.2⟩
      · intro pl₁ h1 pl₂ h2 heq
        simp only [Finset.mem_filter] at h1 h2
        exact Prod.ext heq (h1.2.trans h2.2.symm)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hpℓ⟩
        exact ⟨(p, ℓ), by simp [Finset.mem_filter, Finset.mem_product, hpP, hℓ, hpℓ], rfl⟩
    rw [hsum_inc]
    calc k * L.card = ∑ _ℓ ∈ L, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ ℓ ∈ L, (P.filter (fun p => p ∈ ℓ)).card := Finset.sum_le_sum hrich
  have hinc_r : (k : ℝ) * (L.card : ℝ) ≤ (incidenceCount P L : ℝ) := by exact_mod_cast hinc_ge
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  set n : ℝ := (P.card : ℝ)
  set m : ℝ := (L.card : ℝ)
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  have hm_nn : 0 ≤ m := Nat.cast_nonneg _
  have hkm : ((k : ℝ) / 2) * m ≤ 4 * (n * m) ^ ((2 : ℝ) / 3) + 4 * n := by nlinarith
  by_cases hcase : (n * m) ^ ((2 : ℝ) / 3) ≤ n
  · have hm_le : m ≤ 16 * n / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]; nlinarith
    have hnn : 0 ≤ 4096 * n ^ 2 / (k : ℝ) ^ 3 := by positivity
    linarith
  · push Not at hcase
    have hkm2 : (k : ℝ) * m ≤ 16 * (n * m) ^ ((2 : ℝ) / 3) := by nlinarith
    have hcub : ((k : ℝ) * m) ^ 3 ≤ (16 * (n * m) ^ ((2 : ℝ) / 3)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hkm2 3
    have hrhs3 : (16 * (n * m) ^ ((2 : ℝ) / 3)) ^ 3 = 4096 * n ^ 2 * m ^ 2 := by
      rw [mul_pow]
      have hpow : ((n * m) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (n * m) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hn_nn hm_nn)]; norm_num
      rw [hpow]; ring
    rw [hrhs3] at hcub
    by_cases hm0 : m = 0
    · rw [hm0]; positivity
    · have hm_pos : 0 < m := lt_of_le_of_ne hm_nn (Ne.symm hm0)
      have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hm_pos
      have hk3_pos : 0 < (k : ℝ) ^ 3 := pow_pos hk_pos 3
      have hm_le : m ≤ 4096 * n ^ 2 / (k : ℝ) ^ 3 := by
        rw [le_div_iff₀ hk3_pos]
        have hmul : (m * (k : ℝ) ^ 3) * m ^ 2 ≤ (4096 * n ^ 2) * m ^ 2 := by
          have : ((k : ℝ) * m) ^ 3 = (m * (k : ℝ) ^ 3) * m ^ 2 := by ring
          linarith
        exact le_of_mul_le_mul_right hmul hm2_pos
      have hnn : 0 ≤ 16 * n / (k : ℝ) := by positivity
      linarith

open Classical in
/-- **Erdős Problem #1069 (`JSP-000888`, `[SzTr83]`, `[Er87b]`, `[Sa87]`):**
There exists an absolute constant `C > 0` such that for any finite set `P` of `n` points in `ℝ²`
and any `k` with `2 ≤ k ≤ √n`, the number of `k`-rich affine lines is at most `C * n² / k³`. -/
theorem erdos_1069 :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset P2) (L : Finset (Set P2)) (k : ℕ),
      2 ≤ k → (k : ℝ) ^ 2 ≤ (P.card : ℝ) →
      (∀ ℓ ∈ L, IsAffineLine ℓ) →
      (∀ ℓ ∈ L, k ≤ (P.filter (fun p => p ∈ ℓ)).card) →
      (L.card : ℝ) ≤ C * (P.card : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
  refine ⟨4112, by norm_num, ?_⟩
  intro P L k hk hk2 hL hrich
  have hrb := rich_lines_bound P L k hk hL hrich
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hterm : (P.card : ℝ) / (k : ℝ) ≤ (P.card : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ hk_pos (pow_pos hk_pos 3)]
    have hn_nn : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
    have hmul : (P.card : ℝ) * (k : ℝ) ^ 2 ≤ (P.card : ℝ) ^ 2 := by nlinarith
    have hmul' := mul_le_mul_of_nonneg_right hmul (le_of_lt hk_pos)
    linarith
  calc (L.card : ℝ)
      ≤ 4096 * (P.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + 16 * (P.card : ℝ) / (k : ℝ) := hrb
    _ = 4096 * ((P.card : ℝ) ^ 2 / (k : ℝ) ^ 3) + 16 * ((P.card : ℝ) / (k : ℝ)) := by ring
    _ ≤ 4096 * ((P.card : ℝ) ^ 2 / (k : ℝ) ^ 3) + 16 * ((P.card : ℝ) ^ 2 / (k : ℝ) ^ 3) := by linarith
    _ = 4112 * (P.card : ℝ) ^ 2 / (k : ℝ) ^ 3 := by ring

/-!
## Part 5: Matching Lower Bound Construction (`Ω(n² / k³)` `k`-Rich Lines)
-/

open Classical in
/-- **Matching Lower Bound for Erdős Problem #1069 (`[SzTr83]`):**
There exists an absolute constant `c > 0` (`c = 1 / 16`) such that for all `n, k : ℕ` with
`2 ≤ k` and `2 * k² ≤ n`, there exist a set `P` of `n` points in `ℝ²` and a set `L` of at least
`c * n² / k³` distinct `k`-rich affine lines. -/
theorem rich_lines_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n k : ℕ), 2 ≤ k → 2 * k ^ 2 ≤ n →
      ∃ (P : Finset P2) (L : Finset (Set P2)),
        P.card = n ∧
        (∀ ℓ ∈ L, IsAffineLine ℓ) ∧
        (∀ ℓ ∈ L, k ≤ (P.filter (fun p => p ∈ ℓ)).card) ∧
        c * (n : ℝ) ^ 2 / (k : ℝ) ^ 3 ≤ (L.card : ℝ) := by
  classical
  refine ⟨1 / 16, by norm_num, ?_⟩
  intro n k hk hnk
  set h : ℕ := n / (2 * k ^ 2)
  have hh_pos : 1 ≤ h := by
    dsimp [h]; exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have hmul_le : 2 * k ^ 2 * h ≤ n := Nat.mul_div_le n (2 * k ^ 2)
  have hn_lt : n < 2 * k ^ 2 * (h + 1) := by
    have := Nat.lt_mul_div_succ n (show 0 < 2 * k ^ 2 by positivity)
    simpa [h] using this
  have hn_le4 : n ≤ 4 * k ^ 2 * h := by
    have : h + 1 ≤ 2 * h := by omega
    nlinarith
  -- Construct the `k × (2 * k * h)` integer grid `P_grid`, plus `n - 2*k^2*h` padding points `(-1, j)`!
  let P_grid : Finset P2 :=
    ((Finset.range k) ×ˢ (Finset.range (2 * k * h))).image (fun xy : ℕ × ℕ => ((xy.1 : ℝ), (xy.2 : ℝ)))
  let P_pad : Finset P2 :=
    (Finset.range (n - 2 * k ^ 2 * h)).image (fun j : ℕ => ((-1 : ℝ), (j : ℝ)))
  let P : Finset P2 := P_grid ∪ P_pad
  have hgrid_card : P_grid.card = 2 * k ^ 2 * h := by
    rw [Finset.card_image_of_injective _ (fun a b hab => by
      have h1 : (a.1 : ℝ) = (b.1 : ℝ) := congrArg Prod.fst hab
      have h2 : (a.2 : ℝ) = (b.2 : ℝ) := congrArg Prod.snd hab
      exact Prod.ext (Nat.cast_injective h1) (Nat.cast_injective h2))]
    rw [Finset.card_product, Finset.card_range, Finset.card_range]; ring
  have hpad_card : P_pad.card = n - 2 * k ^ 2 * h := by
    dsimp [P_pad]
    rw [Finset.card_image_of_injective _ (fun (a b : ℕ) hab => Nat.cast_injective (congrArg Prod.snd hab))]
    exact Finset.card_range _
  have hdisj : Disjoint P_grid P_pad := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨⟨x, y⟩, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j, _, hj⟩
    have hx : (-1 : ℝ) = (x : ℝ) := congrArg Prod.fst hj
    have : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
    linarith
  have hP_card : P.card = n := by
    rw [Finset.card_union_of_disjoint hdisj, hgrid_card, hpad_card]; omega
  -- Construct lines `y = a * x + b` for `0 ≤ a < h`, `0 ≤ b < k * h`:
  let lineOf : ℕ × ℕ → Set P2 := fun ab => {p : P2 | (ab.1 : ℝ) * p.1 - p.2 + (ab.2 : ℝ) = 0}
  let L : Finset (Set P2) := ((Finset.range h) ×ˢ (Finset.range (k * h))).image lineOf
  have hline_inj : Function.Injective lineOf := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have h0 : ((0 : ℝ), (b₁ : ℝ)) ∈ lineOf (a₁, b₁) := by simp [lineOf]
    rw [heq] at h0
    have hb_r : (b₁ : ℝ) = (b₂ : ℝ) := by
      change (a₂ : ℝ) * 0 - (b₁ : ℝ) + (b₂ : ℝ) = 0 at h0; linarith
    have hb : b₁ = b₂ := Nat.cast_injective hb_r
    have h1 : ((1 : ℝ), (a₁ : ℝ) + (b₁ : ℝ)) ∈ lineOf (a₁, b₁) := by
      change (a₁ : ℝ) * 1 - ((a₁ : ℝ) + (b₁ : ℝ)) + (b₁ : ℝ) = 0; ring
    rw [heq] at h1
    have ha_r : (a₁ : ℝ) = (a₂ : ℝ) := by
      change (a₂ : ℝ) * 1 - ((a₁ : ℝ) + (b₁ : ℝ)) + (b₂ : ℝ) = 0 at h1; linarith
    exact Prod.ext (Nat.cast_injective ha_r) hb
  have hL_card : L.card = k * h ^ 2 := by
    rw [Finset.card_image_of_injective _ hline_inj, Finset.card_product,
      Finset.card_range, Finset.card_range]; ring
  refine ⟨P, L, hP_card, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    rcases Finset.mem_image.mp hℓ with ⟨⟨a, b⟩, _, rfl⟩
    refine ⟨(a : ℝ), -1, (b : ℝ), Or.inr (by norm_num), ?_⟩
    ext p; simp [lineOf, sub_eq_add_neg]
  · intro ℓ hℓ
    rcases Finset.mem_image.mp hℓ with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [Finset.mem_range] at ha hb
    -- Inject `x ∈ Finset.range k` into `P.filter (· ∈ lineOf (a, b))` via `x ↦ (x, a * x + b)`!
    have hle : (Finset.range k).card ≤ (P.filter (fun p => p ∈ lineOf (a, b))).card := by
      refine Finset.card_le_card_of_injOn (fun x : ℕ => ((x : ℝ), ((a * x + b : ℕ) : ℝ))) ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_range] at hx
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_union_left P_pad ?_, ?_⟩
        · refine Finset.mem_image.mpr ⟨(x, a * x + b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx,
            Finset.mem_range.mpr ?_⟩, rfl⟩
          have h1 : a * x < h * k := by nlinarith
          have h2 : h * k = k * h := mul_comm h k
          have h3 : 2 * k * h = 2 * (k * h) := by ring
          omega
        · change (a : ℝ) * (x : ℝ) - ((a * x + b : ℕ) : ℝ) + (b : ℝ) = 0
          push_cast; ring
      · intro x₁ _ x₂ _ heq
        exact Nat.cast_injective (congrArg Prod.fst heq)
    rwa [Finset.card_range] at hle
  · -- Check `(1 / 16) * n^2 / k^3 ≤ k * h^2`: since `n ≤ 4 * k^2 * h`, `n^2 ≤ 16 * k^4 * h^2`!
    rw [hL_card]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hn_r : (n : ℝ) ≤ 4 * (k : ℝ) ^ 2 * (h : ℝ) := by exact_mod_cast hn_le4
    rw [div_le_iff₀ (pow_pos hk_pos 3)]
    have hn2 : (n : ℝ) ^ 2 ≤ (4 * (k : ℝ) ^ 2 * (h : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hn_r 2
    push_cast
    nlinarith [sq_nonneg (k : ℝ), sq_nonneg (h : ℝ)]

end JSP000888
