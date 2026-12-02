import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# JSP-000799 (Erdős Problem #960) — Many Ordinary Lines with No Ordinary Clique

## Original Problem
([Er84, p. 102], https://www.erdosproblems.com/960):
Let `r, k ≥ 2` be fixed. Let `A ⊂ ℝ²` be a set of `n` points with no `k` points on a line.
Let `f_{r,k}(n)` be the threshold such that if `A` determines at least `f_{r,k}(n)` ordinary
lines (lines containing exactly two points of `A`), then `A` contains an `r`-element subset
`A' ⊆ A` whose `C(r, 2)` connecting lines are all ordinary. Is it true that `f_{r,k}(n) = o(n²)`?

## Result Formalized
Clean-room formalization of the negative resolution for all nontrivial parameters `r ≥ 3, k ≥ 4`
(Alexeev–Putterman–Sawhney–Sellke–Valiant [APSSV26b], Theorem 2.1):
for every `r ≥ 3`, `k ≥ 4`, and `n ≥ 72`, there exists an `n`-point planar set `A ⊂ ℝ²` with
- no `k` (indeed no `4`) collinear points,
- bipartite (hence triangle-free and `K_r`-free) ordinary-line graph, and
- at least `n² / 12 - (10 / 3) * n` ordinary lines.

## Proof Method
Instead of relying on Lie-group classification of smooth real elliptic curves, we embed the
cyclic group `ZMod (7 * m)` directly onto a projectively shifted real acnodal cubic curve
`φ(u) = (X(θ u) / W(θ u), Y(θ u) / W(θ u))` where `X(t) = sin² t · cos t`, `Y(t) = sin t`,
`Z(t) = cos³ t`, `W(t) = Z(t) + λ Y(t)`, and `θ(u) = π · u / (7m) + π / 6`.
An exact trigonometric determinant identity yields
`Collinear3 (φ u) (φ v) (φ w) ↔ u + v + w = 0` in `ZMod (7 * m)`,
from which the mod-7 coset construction and size adjustment `A = (C \ H) ∪ T_s` follow by
elementary finite arithmetic.
-/

namespace JSP000799

/-! ### 1. Planar Collinearity, Ordinary Pairs, and Ordinary Lines -/

/-- Three points in `ℝ²` are collinear iff the signed area determinant vanishes. -/
def Collinear3 (p q r : ℝ × ℝ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) = 0

lemma collinear3_self_left (p q : ℝ × ℝ) : Collinear3 p q p := by
  unfold Collinear3; ring

lemma collinear3_self_right (p q : ℝ × ℝ) : Collinear3 p q q := by
  unfold Collinear3; ring

lemma collinear3_comm (p q r : ℝ × ℝ) : Collinear3 p q r ↔ Collinear3 q p r := by
  unfold Collinear3
  constructor <;> intro h <;> linarith

lemma collinear3_rot (p q r : ℝ × ℝ) : Collinear3 p q r ↔ Collinear3 q r p := by
  unfold Collinear3
  constructor <;> intro h <;> linarith

/-- Two distinct points `p, q ∈ A` span an **ordinary line** of `A` iff no third point of `A`
    is collinear with `p` and `q`. -/
def IsOrdinaryPair (A : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ ∀ x ∈ A, Collinear3 p q x → x = p ∨ x = q

lemma isOrdinaryPair_symm {A : Finset (ℝ × ℝ)} {p q : ℝ × ℝ} :
    IsOrdinaryPair A p q → IsOrdinaryPair A q p := by
  rintro ⟨hp, hq, hne, hord⟩
  refine ⟨hq, hp, hne.symm, fun x hx hcol => ?_⟩
  rcases hord x hx ((collinear3_comm p q x).mpr hcol) with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The finite set of ordinary lines determined by `A`, represented canonically as their
    unique 2-point intersections `{p, q} ⊆ A`. -/
noncomputable def ordinaryLines (A : Finset (ℝ × ℝ)) : Finset (Finset (ℝ × ℝ)) := by
  classical
  exact (A.powersetCard 2).filter fun e =>
    ∃ p q, e = {p, q} ∧ IsOrdinaryPair A p q

/-! ### 2. Exact Trigonometric Determinant Identity on the Real Acnodal Cubic -/

private lemma trig_cubic_det (t₁ t₂ t₃ : ℝ) :
    (Real.sin t₁ ^ 2 * Real.cos t₁) * (Real.sin t₂ * Real.cos t₃ ^ 3 - Real.sin t₃ * Real.cos t₂ ^ 3)
    - Real.sin t₁ * ((Real.sin t₂ ^ 2 * Real.cos t₂) * Real.cos t₃ ^ 3 -
        (Real.sin t₃ ^ 2 * Real.cos t₃) * Real.cos t₂ ^ 3)
    + Real.cos t₁ ^ 3 * ((Real.sin t₂ ^ 2 * Real.cos t₂) * Real.sin t₃ -
        (Real.sin t₃ ^ 2 * Real.cos t₃) * Real.sin t₂)
    = -(Real.sin (t₂ - t₁) * Real.sin (t₃ - t₁) * Real.sin (t₃ - t₂) *
        Real.cos (t₁ + t₂ + t₃)) := by
  rw [Real.sin_sub, Real.sin_sub, Real.sin_sub, Real.cos_add, Real.cos_add, Real.sin_add]
  have h1 := Real.sin_sq_add_cos_sq t₁
  have h2 := Real.sin_sq_add_cos_sq t₂
  have h3 := Real.sin_sq_add_cos_sq t₃
  set s1 := Real.sin t₁
  set c1 := Real.cos t₁
  set s2 := Real.sin t₂
  set c2 := Real.cos t₂
  set s3 := Real.sin t₃
  set c3 := Real.cos t₃
  linear_combination
    (-c1 * c2 ^ 3 * s3 + c1 * c2 ^ 3 * s3 * c3 ^ 2 + c1 * c2 ^ 3 * s3 ^ 3 +
      c1 * s2 * c3 ^ 3 - c1 * s2 * c2 ^ 2 * c3 ^ 3 - c1 * s2 ^ 3 * c3 ^ 3 -
      s1 * c2 ^ 3 * s3 ^ 2 * c3 + s1 * s2 ^ 2 * c2 * c3 ^ 3) * h1
    + (-c1 * s2 * c3 ^ 3 + c1 ^ 3 * c2 * s3 - c1 ^ 3 * c2 * s3 * c3 ^ 2 -
      c1 ^ 3 * c2 * s3 ^ 3 + c1 ^ 3 * s2 * c3 ^ 3 + c1 ^ 3 * s2 * s3 ^ 2 * c3) * h2
    + (c1 * c2 ^ 3 * s3 - c1 ^ 3 * c2 * s3) * h3

/-- Algebraic relation between `Collinear3` on projective quotients `(X/W, Y/W)` with
    `W = Z + lam * Y` and the 3×3 determinant `det(X, Y, Z)`. -/
private lemma collinear3_proj_iff {x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ lam : ℝ}
    (hw₁ : z₁ + lam * y₁ ≠ 0) (hw₂ : z₂ + lam * y₂ ≠ 0) (hw₃ : z₃ + lam * y₃ ≠ 0) :
    Collinear3 (x₁ / (z₁ + lam * y₁), y₁ / (z₁ + lam * y₁))
               (x₂ / (z₂ + lam * y₂), y₂ / (z₂ + lam * y₂))
               (x₃ / (z₃ + lam * y₃), y₃ / (z₃ + lam * y₃)) ↔
    x₁ * (y₂ * z₃ - y₃ * z₂) - y₁ * (x₂ * z₃ - x₃ * z₂) + z₁ * (x₂ * y₃ - x₃ * y₂) = 0 := by
  unfold Collinear3
  have hmul : (z₁ + lam * y₁) * (z₂ + lam * y₂) * (z₃ + lam * y₃) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hw₁ hw₂) hw₃
  have halg :
      ((x₂ / (z₂ + lam * y₂) - x₁ / (z₁ + lam * y₁)) *
        (y₃ / (z₃ + lam * y₃) - y₁ / (z₁ + lam * y₁)) -
       (y₂ / (z₂ + lam * y₂) - y₁ / (z₁ + lam * y₁)) *
        (x₃ / (z₃ + lam * y₃) - x₁ / (z₁ + lam * y₁))) *
      ((z₁ + lam * y₁) * (z₂ + lam * y₂) * (z₃ + lam * y₃)) =
      x₁ * (y₂ * z₃ - y₃ * z₂) - y₁ * (x₂ * z₃ - x₃ * z₂) + z₁ * (x₂ * y₃ - x₃ * y₂) := by
    field_simp [hw₁, hw₂, hw₃]
    ring
  constructor
  · intro h; rw [← halg, h, zero_mul]
  · intro h
    have h0 : ((x₂ / (z₂ + lam * y₂) - x₁ / (z₁ + lam * y₁)) *
        (y₃ / (z₃ + lam * y₃) - y₁ / (z₁ + lam * y₁)) -
       (y₂ / (z₂ + lam * y₂) - y₁ / (z₁ + lam * y₁)) *
        (x₃ / (z₃ + lam * y₃) - x₁ / (z₁ + lam * y₁))) *
        ((z₁ + lam * y₁) * (z₂ + lam * y₂) * (z₃ + lam * y₃)) = 0 := by
      rw [halg, h]
    exact (mul_eq_zero.mp h0).resolve_right hmul

/-- Embedding of `ZMod M` (`M ≥ 1`) into `ℝ²` such that three distinct points are collinear
    iff their indices sum to `0` in `ZMod M`. -/
lemma exists_cubic_group_embedding (M : ℕ) [NeZero M] :
    ∃ φ : ZMod M → ℝ × ℝ,
      Function.Injective φ ∧
      ∀ u v w : ZMod M, u ≠ v → u ≠ w → v ≠ w →
        (Collinear3 (φ u) (φ v) (φ w) ↔ u + v + w = 0) := by
  have hM_pos : 0 < M := NeZero.pos M
  have hM_real : (0 : ℝ) < (M : ℝ) := by positivity
  let α : ZMod M → ℝ := fun u => Real.pi * (u.val : ℝ) / (M : ℝ)
  let θ : ZMod M → ℝ := fun u => α u + Real.pi / 6
  let X : ℝ → ℝ := fun t => Real.sin t ^ 2 * Real.cos t
  let Y : ℝ → ℝ := fun t => Real.sin t
  let Z : ℝ → ℝ := fun t => Real.cos t ^ 3
  -- Pick `lam` avoiding all finitely many bad values `-Z (θ u) / Y (θ u)`.
  let lam : ℝ := 1 + ∑ u : ZMod M, |Z (θ u) / Y (θ u)|
  have hW_ne : ∀ u : ZMod M, Z (θ u) + lam * Y (θ u) ≠ 0 := by
    intro u hzero
    by_cases hY : Y (θ u) = 0
    · have hZ : Z (θ u) = 0 := by rw [hY, mul_zero, add_zero] at hzero; exact hzero
      have hs : Real.sin (θ u) = 0 := hY
      have hc : Real.cos (θ u) = 0 := by
        have hpow : Real.cos (θ u) ^ 3 = 0 := hZ
        exact (pow_eq_zero_iff (by norm_num)).mp hpow
      have h1 := Real.sin_sq_add_cos_sq (θ u)
      rw [hs, hc] at h1
      norm_num at h1
    · have hlam_eq : lam = -(Z (θ u) / Y (θ u)) := by
        field_simp [hY]
        linarith
      have hterm_le : |Z (θ u) / Y (θ u)| ≤ ∑ v : ZMod M, |Z (θ v) / Y (θ v)| :=
        Finset.single_le_sum (f := fun v : ZMod M => |Z (θ v) / Y (θ v)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ u)
      have hle_abs : -(Z (θ u) / Y (θ u)) ≤ |Z (θ u) / Y (θ u)| := neg_le_abs _
      dsimp only [lam] at hlam_eq
      linarith
  let φ : ZMod M → ℝ × ℝ := fun u =>
    (X (θ u) / (Z (θ u) + lam * Y (θ u)), Y (θ u) / (Z (θ u) + lam * Y (θ u)))
  -- Helper: `0 ≤ α u < π` and `sin (θ u - θ v) = 0 ↔ u = v`.
  have hα_range : ∀ u : ZMod M, 0 ≤ α u ∧ α u < Real.pi := by
    intro u
    constructor
    · dsimp only [α]; positivity
    · dsimp only [α]
      have hu : (u.val : ℝ) < (M : ℝ) := by exact_mod_cast u.val_lt
      rw [div_lt_iff₀ hM_real]
      nlinarith [Real.pi_pos]
  have hsin_diff_ne : ∀ {u v : ZMod M}, u ≠ v → Real.sin (θ u - θ v) ≠ 0 := by
    intro u v huv hsin
    have hdiff : θ u - θ v = α u - α v := by dsimp only [θ]; ring
    rw [hdiff] at hsin
    have hlt_pi : |α u - α v| < Real.pi := by
      have hu := hα_range u
      have hv := hα_range v
      rw [abs_lt]
      constructor <;> linarith
    have h0 : α u - α v = 0 := by
      rcases lt_trichotomy (α u - α v) 0 with hneg | hzero | hpos
      · have hgt : -Real.pi < α u - α v := (abs_lt.mp hlt_pi).1
        have hpos_neg : 0 < -(α u - α v) := by linarith
        have hlt_neg : -(α u - α v) < Real.pi := by linarith
        have hs_pos : 0 < Real.sin (-(α u - α v)) := Real.sin_pos_of_pos_of_lt_pi hpos_neg hlt_neg
        rw [Real.sin_neg] at hs_pos
        linarith
      · exact hzero
      · have hlt : α u - α v < Real.pi := (abs_lt.mp hlt_pi).2
        have hs_pos : 0 < Real.sin (α u - α v) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
        linarith
    have hval_eq : (u.val : ℝ) = (v.val : ℝ) := by
      dsimp only [α] at h0
      have := sub_eq_zero.mp h0
      field_simp [ne_of_gt hM_real, ne_of_gt Real.pi_pos] at this
      exact this
    have hval_nat : u.val = v.val := by exact_mod_cast hval_eq
    exact huv (ZMod.val_injective M hval_nat)
  -- Injectivity of `φ`.
  have hφ_inj : Function.Injective φ := by
    intro u v hEq
    by_contra huv
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    dsimp only [φ] at h1 h2
    have hw1 := hW_ne u
    have hw2 := hW_ne v
    have hXW : X (θ u) * (Z (θ v) + lam * Y (θ v)) = X (θ v) * (Z (θ u) + lam * Y (θ u)) := by
      rwa [div_eq_div_iff hw1 hw2] at h1
    have hYW : Y (θ u) * (Z (θ v) + lam * Y (θ v)) = Y (θ v) * (Z (θ u) + lam * Y (θ u)) := by
      rwa [div_eq_div_iff hw1 hw2] at h2
    have hYZ : Y (θ u) * Z (θ v) = Y (θ v) * Z (θ u) := by linarith
    -- Show `sin (θ u - θ v) = 0`, contradicting `hsin_diff_ne huv`.
    apply hsin_diff_ne huv
    rw [Real.sin_sub]
    dsimp only [X, Y, Z] at hXW hYZ
    by_cases hsu : Real.sin (θ u) = 0
    · have hcu_ne : Real.cos (θ u) ≠ 0 := by
        intro hc; have h := Real.sin_sq_add_cos_sq (θ u); rw [hsu, hc] at h; norm_num at h
      have hsv : Real.sin (θ v) = 0 := by
        rw [hsu, zero_mul] at hYZ
        have hcz : Real.cos (θ u) ^ 3 ≠ 0 := pow_ne_zero 3 hcu_ne
        exact (mul_eq_zero.mp hYZ.symm).resolve_right hcz
      rw [hsu, hsv]; ring
    · have hXY : Real.sin (θ u) ^ 2 * Real.cos (θ u) * Real.sin (θ v) =
          Real.sin (θ v) ^ 2 * Real.cos (θ v) * Real.sin (θ u) := by
        have hmul1 : (Real.sin (θ u) ^ 2 * Real.cos (θ u) * (Real.cos (θ v) ^ 3 + lam * Real.sin (θ v))) * Real.sin (θ v) =
            (Real.sin (θ v) ^ 2 * Real.cos (θ v) * (Real.cos (θ u) ^ 3 + lam * Real.sin (θ u))) * Real.sin (θ v) :=
          congrArg (· * Real.sin (θ v)) hXW
        -- Better: from `X u / W u = X v / W v` and `Y u / W u = Y v / W v`, `X u * Y v = X v * Y u`.
        have hXY_direct : X (θ u) * Y (θ v) = X (θ v) * Y (θ u) := by
          have h1' : X (θ u) * (Z (θ v) + lam * Y (θ v)) * Y (θ v) =
              X (θ v) * (Z (θ u) + lam * Y (θ u)) * Y (θ v) := congrArg (· * Y (θ v)) hXW
          have h2' : Y (θ u) * (Z (θ v) + lam * Y (θ v)) =
              Y (θ v) * (Z (θ u) + lam * Y (θ u)) := hYW
          have h3' : (X (θ u) * Y (θ v) - X (θ v) * Y (θ u)) * (Z (θ v) + lam * Y (θ v)) = 0 := by
            linear_combination h1' - X (θ v) * h2'
          have h4' := (mul_eq_zero.mp h3').resolve_right hw2
          linarith
        exact hXY_direct
      by_cases hsv : Real.sin (θ v) = 0
      · rw [hsv, zero_mul] at hYZ
        have hcv_ne : Real.cos (θ v) ≠ 0 := by
          intro hc; have h := Real.sin_sq_add_cos_sq (θ v); rw [hsv, hc] at h; norm_num at h
        have : Real.sin (θ u) = 0 := (mul_eq_zero.mp hYZ).resolve_right (pow_ne_zero 3 hcv_ne)
        exact (hsu this).elim
      · have hsc : Real.sin (θ u) * Real.cos (θ u) = Real.sin (θ v) * Real.cos (θ v) := by
          have : (Real.sin (θ u) * Real.cos (θ u) - Real.sin (θ v) * Real.cos (θ v)) *
              (Real.sin (θ u) * Real.sin (θ v)) = 0 := by linarith
          have h0 := (mul_eq_zero.mp this).resolve_right (mul_ne_zero hsu hsv)
          linarith
        -- Multiply `hsc` and `hYZ` to deduce `cos^4 (θ u) = cos^4 (θ v)`, hence `cos^2` equal.
        have hcos4 : Real.cos (θ u) ^ 4 = Real.cos (θ v) ^ 4 := by
          have : (Real.cos (θ u) ^ 4 - Real.cos (θ v) ^ 4) * (Real.sin (θ u) * Real.sin (θ v)) = 0 := by
            linear_combination
              Real.cos (θ u) ^ 3 * Real.sin (θ v) * hsc - Real.sin (θ v) * Real.cos (θ v) * hYZ
          have h0 := (mul_eq_zero.mp this).resolve_right (mul_ne_zero hsu hsv)
          linarith
        have hcos2 : Real.cos (θ u) ^ 2 = Real.cos (θ v) ^ 2 := by
          have hfac : (Real.cos (θ u) ^ 2 - Real.cos (θ v) ^ 2) *
              (Real.cos (θ u) ^ 2 + Real.cos (θ v) ^ 2) = 0 := by linarith
          rcases mul_eq_zero.mp hfac with hsub | hadd
          · linarith
          · have h1 : Real.cos (θ u) ^ 2 ≥ 0 := sq_nonneg _
            have h2 : Real.cos (θ v) ^ 2 ≥ 0 := sq_nonneg _
            linarith
        by_cases hcu : Real.cos (θ u) = 0
        · have hcv : Real.cos (θ v) = 0 := by
            rw [hcu] at hcos2; exact sq_eq_zero_iff.mp (by linarith)
          rw [hcu, hcv]; ring
        · have hmul_sub : (Real.sin (θ u) * Real.cos (θ v) - Real.cos (θ u) * Real.sin (θ v)) *
              Real.cos (θ u) = 0 := by
            linear_combination Real.cos (θ v) * hsc - Real.sin (θ v) * hcos2
          exact (mul_eq_zero.mp hmul_sub).resolve_right hcu
  -- Collinearity criterion.
  refine ⟨φ, hφ_inj, ?_⟩
  intro u v w huv huw hvw
  rw [collinear3_proj_iff (hW_ne u) (hW_ne v) (hW_ne w)]
  rw [trig_cubic_det (θ u) (θ v) (θ w)]
  have h1 : Real.sin (θ v - θ u) ≠ 0 := hsin_diff_ne huv.symm
  have h2 : Real.sin (θ w - θ u) ≠ 0 := hsin_diff_ne huw.symm
  have h3 : Real.sin (θ w - θ v) ≠ 0 := hsin_diff_ne hvw.symm
  have hcos_eq : Real.cos (θ u + θ v + θ w) = -Real.sin (α u + α v + α w) := by
    have hsum : θ u + θ v + θ w = (α u + α v + α w) + Real.pi / 2 := by
      dsimp only [θ]; ring
    rw [hsum, Real.cos_add_pi_div_two]
  rw [hcos_eq]
  have hprod_ne : Real.sin (θ v - θ u) * Real.sin (θ w - θ u) * Real.sin (θ w - θ v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1 h2) h3
  have hiff1 :
      -(Real.sin (θ v - θ u) * Real.sin (θ w - θ u) * Real.sin (θ w - θ v) *
        -Real.sin (α u + α v + α w)) = 0 ↔ Real.sin (α u + α v + α w) = 0 := by
    constructor
    · intro h
      have h' : (Real.sin (θ v - θ u) * Real.sin (θ w - θ u) * Real.sin (θ w - θ v)) *
          Real.sin (α u + α v + α w) = 0 := by linarith
      exact (mul_eq_zero.mp h').resolve_left hprod_ne
    · intro h; rw [h]; ring
  rw [hiff1]
  -- Now `sin (α u + α v + α w) = 0 ↔ u + v + w = 0` in `ZMod M`.
  have hα_sum : α u + α v + α w = Real.pi * ((u.val + v.val + w.val : ℕ) : ℝ) / (M : ℝ) := by
    dsimp only [α]; push_cast; ring
  rw [hα_sum]
  set S : ℕ := u.val + v.val + w.val
  have hS_lt : S < 3 * M := by
    have := u.val_lt; have := v.val_lt; have := w.val_lt; omega
  have hdiv_iff : M ∣ S ↔ u + v + w = 0 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [S]
    simp
  rw [← hdiv_iff]
  constructor
  · intro hsin
    -- `S ∈ [0, 3M)` and `sin (π * S / M) = 0` forces `S ∈ {0, M, 2M}`.
    by_contra hndvd
    have hnot0 : S ≠ 0 := fun h => hndvd (h ▸ dvd_zero M)
    have hnotM : S ≠ M := fun h => hndvd (h ▸ dvd_refl M)
    have hnot2M : S ≠ 2 * M := fun h => hndvd (h ▸ ⟨2, by ring⟩)
    rcases lt_or_gt_of_ne hnotM with hltM | hgtM
    · -- `0 < S < M` -> `0 < π * S / M < π`
      have hpos : 0 < Real.pi * (S : ℝ) / (M : ℝ) := by
        have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hnot0
        positivity
      have hlt : Real.pi * (S : ℝ) / (M : ℝ) < Real.pi := by
        rw [div_lt_iff₀ hM_real]
        have : (S : ℝ) < (M : ℝ) := by exact_mod_cast hltM
        nlinarith [Real.pi_pos]
      exact (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)) hsin
    · rcases lt_or_gt_of_ne hnot2M with hlt2M | hgt2M
      · -- `M < S < 2M` -> `sin (π * S / M) = - sin (π * (S - M) / M) < 0`
        have heq : Real.pi * (S : ℝ) / (M : ℝ) = Real.pi * ((S - M : ℕ) : ℝ) / (M : ℝ) + Real.pi := by
          rw [Nat.cast_sub (le_of_lt hgtM)]
          field_simp [ne_of_gt hM_real]
          ring
        rw [heq, Real.sin_add_pi] at hsin
        have hpos : 0 < Real.pi * ((S - M : ℕ) : ℝ) / (M : ℝ) := by
          have : (0 : ℝ) < ((S - M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S - M)
          positivity
        have hlt : Real.pi * ((S - M : ℕ) : ℝ) / (M : ℝ) < Real.pi := by
          rw [div_lt_iff₀ hM_real]
          have : ((S - M : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : S - M < M)
          nlinarith [Real.pi_pos]
        have hs := Real.sin_pos_of_pos_of_lt_pi hpos hlt
        linarith
      · -- `2M < S < 3M` -> `sin (π * S / M) = sin (π * (S - 2M) / M) > 0`
        have heq : Real.pi * (S : ℝ) / (M : ℝ) = Real.pi * ((S - 2 * M : ℕ) : ℝ) / (M : ℝ) + 2 * Real.pi := by
          rw [Nat.cast_sub (le_of_lt hgt2M)]
          push_cast
          field_simp [ne_of_gt hM_real]
          ring
        rw [heq, Real.sin_add_two_pi] at hsin
        have hpos : 0 < Real.pi * ((S - 2 * M : ℕ) : ℝ) / (M : ℝ) := by
          have : (0 : ℝ) < ((S - 2 * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S - 2 * M)
          positivity
        have hlt : Real.pi * ((S - 2 * M : ℕ) : ℝ) / (M : ℝ) < Real.pi := by
          rw [div_lt_iff₀ hM_real]
          have : ((S - 2 * M : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : S - 2 * M < M)
          nlinarith [Real.pi_pos]
        exact (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)) hsin
  · rintro ⟨q, hSq⟩
    have heq : Real.pi * (S : ℝ) / (M : ℝ) = (q : ℝ) * Real.pi := by
      rw [hSq]; push_cast; field_simp [ne_of_gt hM_real]
    rw [heq]
    exact Real.sin_nat_mul_pi q

/-! ### 3. Mod-7 Coset Construction & Bipartite Ordinary-Line Graph -/

/-- The adjustment subset `T_s ⊆ H` inside the index-7 subgroup `H = ⟨7⟩ ≤ ZMod (7 * m)`. -/
def adjSet (m s : ℕ) : Finset (ZMod (7 * m)) :=
  let h : ZMod (7 * m) := (7 : ZMod (7 * m))
  match s with
  | 0 => ∅
  | 1 => {h}
  | 2 => {h, 2 * h}
  | 3 => {h, 2 * h, -(3 * h)}
  | 4 => {h, 2 * h, -(3 * h), 3 * h}
  | _ => {h, 2 * h, -(3 * h), 3 * h, -(4 * h)}

private lemma val_mul_seven_zmod {m : ℕ} (_hm : 12 ≤ m) {k : ℕ} (hk : k < m) :
    ((k * 7 : ℕ) : ZMod (7 * m)).val = k * 7 := by
  have : NeZero (7 * m) := ⟨by omega⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma val_neg_mul_seven_zmod {m : ℕ} (hm : 12 ≤ m) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < m) :
    (-((k * 7 : ℕ) : ZMod (7 * m))).val = (m - k) * 7 := by
  have : NeZero (7 * m) := ⟨by omega⟩
  have h1 : (-((k * 7 : ℕ) : ZMod (7 * m))) = (((m - k) * 7 : ℕ) : ZMod (7 * m)) := by
    symm
    rw [eq_neg_iff_add_eq_zero]
    have : (m - k) * 7 + k * 7 = 7 * m := by
      have hle : k ≤ m := le_of_lt hk
      zify [hle]; ring
    rw [← Nat.cast_add, this, ZMod.natCast_self]
  rw [h1, val_mul_seven_zmod hm (by omega)]

/-- Helper: `u ∈ H` iff `7 ∣ u.val`. -/
private lemma dvd_seven_of_mem_adjSet {m s : ℕ} (hm : 12 ≤ m) {u : ZMod (7 * m)}
    (hu : u ∈ adjSet m s) : u.val % 7 = 0 := by
  have : NeZero (7 * m) := ⟨by omega⟩
  have h1 : ((7 : ZMod (7 * m)).val) % 7 = 0 := by
    have := val_mul_seven_zmod hm (k := 1) (by omega)
    simpa using congrArg (· % 7) this
  have h2 : ((2 * (7 : ZMod (7 * m))).val) % 7 = 0 := by
    have := val_mul_seven_zmod hm (k := 2) (by omega)
    have hcast : (2 * (7 : ZMod (7 * m))) = ((2 * 7 : ℕ) : ZMod (7 * m)) := by norm_num
    rw [hcast, this]
  have h3 : ((3 * (7 : ZMod (7 * m))).val) % 7 = 0 := by
    have := val_mul_seven_zmod hm (k := 3) (by omega)
    have hcast : (3 * (7 : ZMod (7 * m))) = ((3 * 7 : ℕ) : ZMod (7 * m)) := by norm_num
    rw [hcast, this]
  have hm3 : ((-(3 * (7 : ZMod (7 * m)))).val) % 7 = 0 := by
    have := val_neg_mul_seven_zmod hm (k := 3) (by omega) (by omega)
    have hcast : -(3 * (7 : ZMod (7 * m))) = -((3 * 7 : ℕ) : ZMod (7 * m)) := by norm_num
    rw [hcast, this]; omega
  have hm4 : ((-(4 * (7 : ZMod (7 * m)))).val) % 7 = 0 := by
    have := val_neg_mul_seven_zmod hm (k := 4) (by omega) (by omega)
    have hcast : -(4 * (7 : ZMod (7 * m))) = -((4 * 7 : ℕ) : ZMod (7 * m)) := by norm_num
    rw [hcast, this]; omega
  match s with
  | 0 => simp [adjSet] at hu
  | 1 => simp [adjSet] at hu; rwa [hu]
  | 2 => simp [adjSet] at hu; rcases hu with rfl | rfl <;> assumption
  | 3 => simp [adjSet] at hu; rcases hu with rfl | rfl | rfl <;> assumption
  | 4 => simp [adjSet] at hu; rcases hu with rfl | rfl | rfl | rfl <;> assumption
  | _ + 5 => simp [adjSet] at hu; rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma card_adjSet {m s : ℕ} (hm : 12 ≤ m) (hs : s ≤ 5) :
    (adjSet m s).card = s := by
  have : NeZero (7 * m) := ⟨by omega⟩
  have hv1 : ((7 : ZMod (7 * m))).val = 7 := by
    simpa using val_mul_seven_zmod hm (k := 1) (by omega)
  have hv2 : (2 * (7 : ZMod (7 * m))).val = 14 := by
    have hcast : 2 * (7 : ZMod (7 * m)) = ((2 * 7 : ℕ) : ZMod (7 * m)) := by norm_num
    rw [hcast, val_mul_seven_zmod hm (k := 2) (by omega)]
  have hv3 : (3 * (7 : ZMod (7 * m))).val = 21 := by
    have hcast : 3 * (7 : ZMod (7 * m)) = ((3 * 7 : ℕ) : ZMod (7 * m)) := by norm_num
    rw [hcast, val_mul_seven_zmod hm (k := 3) (by omega)]
  have hvm3 : (-(3 * (7 : ZMod (7 * m)))).val = (m - 3) * 7 := by
    have hcast : -(3 * (7 : ZMod (7 * m))) = -((3 * 7 : ℕ) : ZMod (7 * m)) := by norm_num
    rw [hcast, val_neg_mul_seven_zmod hm (k := 3) (by omega) (by omega)]
  have hvm4 : (-(4 * (7 : ZMod (7 * m)))).val = (m - 4) * 7 := by
    have hcast : -(4 * (7 : ZMod (7 * m))) = -((4 * 7 : ℕ) : ZMod (7 * m)) := by norm_num
    rw [hcast, val_neg_mul_seven_zmod hm (k := 4) (by omega) (by omega)]
  have hne : ∀ x y : ZMod (7 * m), x.val ≠ y.val → x ≠ y := fun x y h hxy => h (by rw [hxy])
  match s with
  | 0 => simp [adjSet]
  | 1 => simp [adjSet]
  | 2 =>
    simp only [adjSet]
    rw [Finset.card_pair (hne _ _ (by omega))]
  | 3 =>
    simp only [adjSet]
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hne _ _ (by omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ (by omega), hne _ _ (by omega)⟩
  | 4 =>
    simp only [adjSet]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hne _ _ (by omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ (by omega), hne _ _ (by omega)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ (by omega), hne _ _ (by omega), hne _ _ (by omega)⟩
  | 5 =>
    simp only [adjSet]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hne _ _ (by omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ (by omega), hne _ _ (by omega)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ (by omega), hne _ _ (by omega), hne _ _ (by omega)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ (by omega), hne _ _ (by omega), hne _ _ (by omega), hne _ _ (by omega)⟩

/-- Modulo-7 arithmetic for `ZMod (7 * m)`: `(u + v).val % 7 = (u.val + v.val) % 7`. -/
private lemma val_add_mod_seven {m : ℕ} [NeZero (7 * m)] (u v : ZMod (7 * m)) :
    (u + v).val % 7 = (u.val + v.val) % 7 := by
  rw [ZMod.val_add]
  have hdvd : 7 ∣ 7 * m := ⟨m, rfl⟩
  exact Nat.mod_mod_of_dvd (u.val + v.val) hdvd

private lemma val_neg_mod_seven {m : ℕ} [NeZero (7 * m)] (u : ZMod (7 * m)) :
    (-u).val % 7 = (7 - u.val % 7) % 7 := by
  have h0 : (u + (-u)).val % 7 = 0 := by simp
  rw [val_add_mod_seven] at h0
  omega

/-- Helper lemma: the induced ordinary-line graph on `adjSet m s` (`s ≤ 5`, `m ≥ 12`)
    is bipartite with explicit color function `adjSide`. -/
private def adjSide (m s : ℕ) (u : ZMod (7 * m)) : Bool :=
  if s ≤ 2 then decide (u = (7 : ZMod (7 * m)))
  else decide (u = (7 : ZMod (7 * m)) ∨ u = 2 * (7 : ZMod (7 * m)) ∨ u = -(3 * (7 : ZMod (7 * m))))

private lemma adjSet_bipartite {m s : ℕ} (hm : 12 ≤ m) (hs : s ≤ 5)
    {u v : ZMod (7 * m)} (huT : u ∈ adjSet m s) (hvT : v ∈ adjSet m s) (huv : u ≠ v)
    (hz : -(u + v) ∉ adjSet m s ∨ -(u + v) = u ∨ -(u + v) = v) :
    adjSide m s u ≠ adjSide m s v := by
  have : NeZero (7 * m) := ⟨by omega⟩
  have hv1 : ((7 : ZMod (7 * m))).val = 7 := by
    simpa using val_mul_seven_zmod hm (k := 1) (by omega)
  have hv2 : (2 * (7 : ZMod (7 * m))).val = 14 := by
    have hcast : 2 * (7 : ZMod (7 * m)) = ((2 * 7 : ℕ) : ZMod (7 * m)) := by norm_num
    rw [hcast, val_mul_seven_zmod hm (k := 2) (by omega)]
  have hv3 : (3 * (7 : ZMod (7 * m))).val = 21 := by
    have hcast : 3 * (7 : ZMod (7 * m)) = ((3 * 7 : ℕ) : ZMod (7 * m)) := by norm_num
    rw [hcast, val_mul_seven_zmod hm (k := 3) (by omega)]
  have hvm3 : (-(3 * (7 : ZMod (7 * m)))).val = (m - 3) * 7 := by
    have hcast : -(3 * (7 : ZMod (7 * m))) = -((3 * 7 : ℕ) : ZMod (7 * m)) := by norm_num
    rw [hcast, val_neg_mul_seven_zmod hm (k := 3) (by omega) (by omega)]
  have hvm4 : (-(4 * (7 : ZMod (7 * m)))).val = (m - 4) * 7 := by
    have hcast : -(4 * (7 : ZMod (7 * m))) = -((4 * 7 : ℕ) : ZMod (7 * m)) := by norm_num
    rw [hcast, val_neg_mul_seven_zmod hm (k := 4) (by omega) (by omega)]
  have hne : ∀ x y : ZMod (7 * m), x.val ≠ y.val → x ≠ y := fun x y h hxy => h (by rw [hxy])
  have h12 : (7 : ZMod (7 * m)) ≠ 2 * 7 := hne _ _ (by omega)
  have h21 : (2 * 7 : ZMod (7 * m)) ≠ 7 := h12.symm
  have h13 : (7 : ZMod (7 * m)) ≠ 3 * 7 := hne _ _ (by omega)
  have h31 : (3 * 7 : ZMod (7 * m)) ≠ 7 := h13.symm
  have h23 : (2 * 7 : ZMod (7 * m)) ≠ 3 * 7 := hne _ _ (by omega)
  have h32 : (3 * 7 : ZMod (7 * m)) ≠ 2 * 7 := h23.symm
  have h1m3 : (7 : ZMod (7 * m)) ≠ -(3 * 7) := hne _ _ (by omega)
  have hm31 : (-(3 * 7) : ZMod (7 * m)) ≠ 7 := h1m3.symm
  have h2m3 : (2 * 7 : ZMod (7 * m)) ≠ -(3 * 7) := hne _ _ (by omega)
  have hm32 : (-(3 * 7) : ZMod (7 * m)) ≠ 2 * 7 := h2m3.symm
  have h3m3 : (3 * 7 : ZMod (7 * m)) ≠ -(3 * 7) := hne _ _ (by omega)
  have hm33 : (-(3 * 7) : ZMod (7 * m)) ≠ 3 * 7 := h3m3.symm
  have h1m4 : (7 : ZMod (7 * m)) ≠ -(4 * 7) := hne _ _ (by omega)
  have hm41 : (-(4 * 7) : ZMod (7 * m)) ≠ 7 := h1m4.symm
  have h2m4 : (2 * 7 : ZMod (7 * m)) ≠ -(4 * 7) := hne _ _ (by omega)
  have hm42 : (-(4 * 7) : ZMod (7 * m)) ≠ 2 * 7 := h2m4.symm
  have h3m4 : (3 * 7 : ZMod (7 * m)) ≠ -(4 * 7) := hne _ _ (by omega)
  have hm43 : (-(4 * 7) : ZMod (7 * m)) ≠ 3 * 7 := h3m4.symm
  have hm3m4 : (-(3 * 7) : ZMod (7 * m)) ≠ -(4 * 7) := hne _ _ (by omega)
  have hm4m3 : (-(4 * 7) : ZMod (7 * m)) ≠ -(3 * 7) := hm3m4.symm
  have hkill : ∀ w : ZMod (7 * m), w ∈ adjSet m s → u + v + w = 0 → w ≠ u → w ≠ v → False := by
    intro w hwT hsum hwu hwv
    have hw_eq : -(u + v) = w := by
      symm
      rw [eq_neg_iff_add_eq_zero]
      linear_combination hsum
    rw [hw_eq] at hz
    rcases hz with hnotT | hwu' | hwv'
    · exact hnotT hwT
    · exact hwu hwu'
    · exact hwv hwv'
  have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  rcases hs_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [adjSet] at huT
  · simp [adjSet] at huT hvT; exact (huv (huT.trans hvT.symm)).elim
  · simp only [adjSet, Finset.mem_insert, Finset.mem_singleton] at huT hvT
    rcases huT with rfl | rfl <;> rcases hvT with rfl | rfl
    · exact (huv rfl).elim
    · simp [adjSide, h21]
    · simp [adjSide, h21]
    · exact (huv rfl).elim
  · exfalso
    simp only [adjSet, Finset.mem_insert, Finset.mem_singleton] at huT hvT
    rcases huT with rfl | rfl | rfl <;> rcases hvT with rfl | rfl | rfl
    · exact huv rfl
    · exact hkill (-(3 * 7)) (by simp [adjSet]) (by ring) hm31 hm32
    · exact hkill (2 * 7) (by simp [adjSet]) (by ring) h21 h2m3
    · exact hkill (-(3 * 7)) (by simp [adjSet]) (by ring) hm32 hm31
    · exact huv rfl
    · exact hkill 7 (by simp [adjSet]) (by ring) h12 h1m3
    · exact hkill (2 * 7) (by simp [adjSet]) (by ring) h2m3 h21
    · exact hkill 7 (by simp [adjSet]) (by ring) h1m3 h12
    · exact huv rfl
  · have ha3 : adjSide m 4 (3 * 7) = false := by
      simp [adjSide, h31, h32, h3m3]
    have ha1 : adjSide m 4 7 = true := by simp [adjSide]
    have ha2 : adjSide m 4 (2 * 7) = true := by simp [adjSide]
    have ham3 : adjSide m 4 (-(3 * 7)) = true := by simp [adjSide]
    simp only [adjSet, Finset.mem_insert, Finset.mem_singleton] at huT hvT
    rcases huT with rfl | rfl | rfl | rfl <;> rcases hvT with rfl | rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact (hkill (-(3 * 7)) (by simp [adjSet]) (by ring) hm31 hm32).elim
    · exact (hkill (2 * 7) (by simp [adjSet]) (by ring) h21 h2m3).elim
    · simp [ha1, ha3]
    · exact (hkill (-(3 * 7)) (by simp [adjSet]) (by ring) hm32 hm31).elim
    · exact (huv rfl).elim
    · exact (hkill 7 (by simp [adjSet]) (by ring) h12 h1m3).elim
    · simp [ha2, ha3]
    · exact (hkill (2 * 7) (by simp [adjSet]) (by ring) h2m3 h21).elim
    · exact (hkill 7 (by simp [adjSet]) (by ring) h1m3 h12).elim
    · exact (huv rfl).elim
    · simp [ham3, ha3]
    · simp [ha3, ha1]
    · simp [ha3, ha2]
    · simp [ha3, ham3]
    · exact (huv rfl).elim
  · have ha3 : adjSide m 5 (3 * 7) = false := by
      simp [adjSide, h31, h32, h3m3]
    have ham4 : adjSide m 5 (-(4 * 7)) = false := by
      simp only [adjSide, show ¬ ((5 : ℕ) ≤ 2) by omega, ↓reduceIte, decide_eq_false_iff_not]
      exact fun h => h.elim hm41 (fun h' => h'.elim hm42 hm4m3)
    have ha1 : adjSide m 5 7 = true := by simp [adjSide]
    have ha2 : adjSide m 5 (2 * 7) = true := by simp [adjSide]
    have ham3 : adjSide m 5 (-(3 * 7)) = true := by simp [adjSide]
    simp only [adjSet, Finset.mem_insert, Finset.mem_singleton] at huT hvT
    rcases huT with rfl | rfl | rfl | rfl | rfl <;> rcases hvT with rfl | rfl | rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact (hkill (-(3 * 7)) (by simp [adjSet]) (by ring) hm31 hm32).elim
    · exact (hkill (2 * 7) (by simp [adjSet]) (by ring) h21 h2m3).elim
    · simp [ha1, ha3]
    · simp [ha1, ham4]
    · exact (hkill (-(3 * 7)) (by simp [adjSet]) (by ring) hm32 hm31).elim
    · exact (huv rfl).elim
    · exact (hkill 7 (by simp [adjSet]) (by ring) h12 h1m3).elim
    · simp [ha2, ha3]
    · simp [ha2, ham4]
    · exact (hkill (2 * 7) (by simp [adjSet]) (by ring) h2m3 h21).elim
    · exact (hkill 7 (by simp [adjSet]) (by ring) h1m3 h12).elim
    · exact (huv rfl).elim
    · simp [ham3, ha3]
    · simp [ham3, ham4]
    · simp [ha3, ha1]
    · simp [ha3, ha2]
    · simp [ha3, ham3]
    · exact (huv rfl).elim
    · exact (hkill 7 (by simp [adjSet]) (by ring) h13 h1m4).elim
    · simp [ham4, ha1]
    · simp [ham4, ha2]
    · simp [ham4, ham3]
    · exact (hkill 7 (by simp [adjSet]) (by ring) h1m4 h13).elim
    · exact (huv rfl).elim

/-- **Main Theorem (JSP-000799 / Erdős Problem #960, Alexeev–Putterman–Sawhney–Sellke–Valiant [APSSV26b]):**
    For every `r ≥ 3`, `k ≥ 4`, and `n ≥ 72`, there exists an `n`-point subset `A ⊂ ℝ²` with
    - no `k` points collinear (indeed every line meets `A` in at most `3` points),
    - no `r`-element subset whose connecting lines are all ordinary (the ordinary-line graph is
      bipartite, hence triangle-free), and
    - at least `n² / 12 - (10 / 3) * n` ordinary lines. -/
theorem erdos_960_lower_bound (r k n : ℕ) (hr : 3 ≤ r) (hk : 4 ≤ k) (hn : 72 ≤ n) :
    ∃ A : Finset (ℝ × ℝ),
      A.card = n ∧
      (∀ p q : ℝ × ℝ, p ≠ q → ∀ L : Finset (ℝ × ℝ), L ⊆ A →
        (∀ x ∈ L, Collinear3 p q x) → L.card < k) ∧
      (∀ A' : Finset (ℝ × ℝ), A' ⊆ A → A'.card = r →
        ∃ p ∈ A', ∃ q ∈ A', p ≠ q ∧ ¬ IsOrdinaryPair A p q) ∧
      (n : ℝ) ^ 2 / 12 - (10 : ℝ) / 3 * (n : ℝ) ≤ ((ordinaryLines A).card : ℝ) := by
  classical
  set m := n / 6
  set s := n % 6
  have hm : 12 ≤ m := by omega
  have hs : s ≤ 5 := by omega
  have hn_eq : 6 * m + s = n := by omega
  have : NeZero (7 * m) := ⟨by omega⟩
  obtain ⟨φ, hφ_inj, hφ_col⟩ := exists_cubic_group_embedding (7 * m)
  let A₀ : Finset (ZMod (7 * m)) := Finset.univ.filter fun u => u.val % 7 ≠ 0
  let Ts : Finset (ZMod (7 * m)) := adjSet m s
  have hdisj : Disjoint A₀ Ts := by
    rw [Finset.disjoint_left]
    intro u huA huT
    have h1 : u.val % 7 ≠ 0 := (Finset.mem_filter.mp huA).2
    have h2 : u.val % 7 = 0 := dvd_seven_of_mem_adjSet hm huT
    exact h1 h2
  let S : Finset (ZMod (7 * m)) := A₀ ∪ Ts
  let A : Finset (ℝ × ℝ) := S.image φ
  -- 1. Cardinality `|A| = n`.
  have hcard_H : (Finset.univ.filter fun u : ZMod (7 * m) => u.val % 7 = 0).card = m := by
    let g : Fin m → ZMod (7 * m) := fun i => ((i.val * 7 : ℕ) : ZMod (7 * m))
    have hg_inj : Function.Injective g := by
      intro i j hij
      have hi := val_mul_seven_zmod hm i.isLt
      have hj := val_mul_seven_zmod hm j.isLt
      have hval := congrArg ZMod.val hij
      dsimp only [g] at hval
      rw [hi, hj] at hval
      exact Fin.ext (by omega)
    have himg : (Finset.univ.filter fun u : ZMod (7 * m) => u.val % 7 = 0) = Finset.univ.image g := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hmod
        refine ⟨⟨u.val / 7, by have := u.val_lt; omega⟩, ?_⟩
        dsimp only [g]
        have heq : u.val / 7 * 7 = u.val := by omega
        rw [heq, ZMod.natCast_zmod_val]
      · rintro ⟨i, rfl⟩
        dsimp only [g]
        rw [val_mul_seven_zmod hm i.isLt]
        omega
    rw [himg, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hcard_A₀ : A₀.card = 6 * m := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod (7 * m)))) (p := fun u => u.val % 7 = 0)
    have htot : (Finset.univ : Finset (ZMod (7 * m))).card = 7 * m := by
      rw [Finset.card_univ, ZMod.card]
    rw [hcard_H, htot] at hsum
    change (Finset.univ.filter fun u : ZMod (7 * m) => ¬ u.val % 7 = 0).card = 6 * m
    omega
  have hcard_S : S.card = n := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hdisj, hcard_A₀, card_adjSet hm hs]
    exact hn_eq
  have hcard_A : A.card = n := by
    dsimp only [A]
    rw [Finset.card_image_of_injective _ hφ_inj, hcard_S]
  -- 2. No `k` (indeed at most `3`) collinear points in `A`.
  have hno_k : ∀ p q : ℝ × ℝ, p ≠ q → ∀ L : Finset (ℝ × ℝ), L ⊆ A →
      (∀ x ∈ L, Collinear3 p q x) → L.card < k := by
    intro p q hpq L hL_sub hL_col
    by_cases hgt2 : L.card ≤ 3
    · omega
    · exfalso
      have hge4 : 4 ≤ L.card := by omega
      obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq hge4
      -- Extract 4 distinct points `x₁, x₂, x₃, x₄ ∈ F`.
      have hne1 : F.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x₁, hx₁⟩ := hne1
      have hne2 : (F.erase x₁).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx₁]; omega)
      obtain ⟨x₂, hx₂⟩ := hne2
      have hne3 : ((F.erase x₁).erase x₂).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx₂, Finset.card_erase_of_mem hx₁]; omega)
      obtain ⟨x₃, hx₃⟩ := hne3
      have hne4 : (((F.erase x₁).erase x₂).erase x₃).Nonempty :=
        Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hx₃, Finset.card_erase_of_mem hx₂, Finset.card_erase_of_mem hx₁]
          omega)
      obtain ⟨x₄, hx₄⟩ := hne4
      have hx₂F : x₂ ∈ F := Finset.mem_of_mem_erase hx₂
      have hx₃F : x₃ ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx₃)
      have hx₄F : x₄ ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx₄))
      have h12 : x₁ ≠ x₂ := (Finset.ne_of_mem_erase hx₂).symm
      have h13 : x₁ ≠ x₃ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx₃)).symm
      have h23 : x₂ ≠ x₃ := (Finset.ne_of_mem_erase hx₃).symm
      have h14 : x₁ ≠ x₄ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx₄))).symm
      have h24 : x₂ ≠ x₄ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx₄)).symm
      have h34 : x₃ ≠ x₄ := (Finset.ne_of_mem_erase hx₄).symm
      -- All 4 lie on the line through `p ≠ q`, so any 3 of them are collinear!
      have hcol_line : ∀ a b c : ℝ × ℝ,
          Collinear3 p q a → Collinear3 p q b → Collinear3 p q c → Collinear3 a b c := by
        intro a b c ha hb hc
        unfold Collinear3 at ha hb hc ⊢
        by_cases hx : q.1 - p.1 ≠ 0
        · have hmul : ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) * (q.1 - p.1) = 0 := by
            linear_combination (c.1 - b.1) * ha + (a.1 - c.1) * hb + (b.1 - a.1) * hc
          exact (mul_eq_zero.mp hmul).resolve_right hx
        · push Not at hx
          have hy : q.2 - p.2 ≠ 0 := by
            intro hy; apply hpq; ext <;> linarith
          have hmul : ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) * (q.2 - p.2) = 0 := by
            linear_combination (c.2 - b.2) * ha + (a.2 - c.2) * hb + (b.2 - a.2) * hc
          exact (mul_eq_zero.mp hmul).resolve_right hy
      have hc1 := hL_col x₁ (hF_sub hx₁)
      have hc2 := hL_col x₂ (hF_sub hx₂F)
      have hc3 := hL_col x₃ (hF_sub hx₃F)
      have hc4 := hL_col x₄ (hF_sub hx₄F)
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp (hL_sub (hF_sub hx₁))
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp (hL_sub (hF_sub hx₂F))
      obtain ⟨u₃, _, rfl⟩ := Finset.mem_image.mp (hL_sub (hF_sub hx₃F))
      obtain ⟨u₄, _, rfl⟩ := Finset.mem_image.mp (hL_sub (hF_sub hx₄F))
      have hu12 : u₁ ≠ u₂ := fun h => h12 (by rw [h])
      have hu13 : u₁ ≠ u₃ := fun h => h13 (by rw [h])
      have hu23 : u₂ ≠ u₃ := fun h => h23 (by rw [h])
      have hu14 : u₁ ≠ u₄ := fun h => h14 (by rw [h])
      have hu24 : u₂ ≠ u₄ := fun h => h24 (by rw [h])
      have hu34 : u₃ ≠ u₄ := fun h => h34 (by rw [h])
      have hsum3 : u₁ + u₂ + u₃ = 0 := (hφ_col u₁ u₂ u₃ hu12 hu13 hu23).mp (hcol_line _ _ _ hc1 hc2 hc3)
      have hsum4 : u₁ + u₂ + u₄ = 0 := (hφ_col u₁ u₂ u₄ hu12 hu14 hu24).mp (hcol_line _ _ _ hc1 hc2 hc4)
      have : u₃ = u₄ := add_left_cancel (hsum3.trans hsum4.symm)
      exact hu34 this
  -- 3. Characterization of ordinary pairs in `S` via `ZMod (7 * m)`.
  have hord_iff : ∀ u v : ZMod (7 * m), u ∈ S → v ∈ S → u ≠ v →
      (IsOrdinaryPair A (φ u) (φ v) ↔ (-(u + v) ∉ S ∨ -(u + v) = u ∨ -(u + v) = v)) := by
    intro u v hu hv huv
    constructor
    · rintro ⟨_, _, _, hord⟩
      by_contra h
      push Not at h
      rcases h with ⟨hzS, hzu, hzv⟩
      have hcol : Collinear3 (φ u) (φ v) (φ (-(u + v))) :=
        (hφ_col u v (-(u + v)) huv hzu.symm hzv.symm).mpr (by ring)
      rcases hord (φ (-(u + v))) (Finset.mem_image_of_mem φ hzS) hcol with h1 | h2
      · exact hzu (hφ_inj h1)
      · exact hzv (hφ_inj h2)
    · intro hdisj_z
      refine ⟨Finset.mem_image_of_mem φ hu, Finset.mem_image_of_mem φ hv,
        fun h => huv (hφ_inj h), ?_⟩
      intro x hx hcol
      obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hx
      by_cases hwu : w = u
      · exact Or.inl (by rw [hwu])
      · by_cases hwv : w = v
        · exact Or.inr (by rw [hwv])
        · have hsum0 : u + v + w = 0 :=
            (hφ_col u v w huv (Ne.symm hwu) (Ne.symm hwv)).mp hcol
          have hw_eq : w = -(u + v) := by
            rw [eq_neg_iff_add_eq_zero]
            linear_combination hsum0
          rcases hdisj_z with hnotS | hzu | hzv
          · exact (hnotS (hw_eq ▸ hwS)).elim
          · exact (hwu (hw_eq.trans hzu)).elim
          · exact (hwv (hw_eq.trans hzv)).elim
  -- 4. Bipartition of the ordinary-line graph -> no ordinary `K_r` for any `r ≥ 3`.
  let side : ZMod (7 * m) → Bool := fun u =>
    if u.val % 7 ≠ 0 then
      decide (u.val % 7 = 1 ∨ u.val % 7 = 2 ∨ u.val % 7 = 4)
    else
      adjSide m s u
  have hbip : ∀ u v : ZMod (7 * m), u ∈ S → v ∈ S → u ≠ v →
      IsOrdinaryPair A (φ u) (φ v) → side u ≠ side v := by
    intro u v hu hv huv hord
    have hz := (hord_iff u v hu hv huv).mp hord
    by_cases hu0 : u.val % 7 ≠ 0
    · by_cases hv0 : v.val % 7 ≠ 0
      · -- Both `u, v ∈ A₀`: `-(u + v) ∉ S` implies `(u + v) % 7 = 0`; or `-(u+v) = u/v`.
        have hmod_cases : (u.val + v.val) % 7 = 0 ∨ (2 * u.val + v.val) % 7 = 0 ∨
            (u.val + 2 * v.val) % 7 = 0 := by
          rcases hz with hnotS | hzu | hzv
          · left
            by_contra hne0
            have hneg_ne : (-(u + v)).val % 7 ≠ 0 := by
              rw [val_neg_mod_seven, val_add_mod_seven]; omega
            have hmemA₀ : -(u + v) ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg_ne⟩
            exact hnotS (Finset.mem_union_left Ts hmemA₀)
          · right; left
            have h0 : (u + u + v).val % 7 = 0 := by
              have : u + u + v = 0 := by
                have := congrArg (· + (u + v)) hzu
                simpa [add_assoc, add_comm, add_left_comm] using this.symm
              rw [this]; simp
            rw [val_add_mod_seven, Nat.add_mod, val_add_mod_seven] at h0
            omega
          · right; right
            have h0 : (u + v + v).val % 7 = 0 := by
              have : u + v + v = 0 := by
                have := congrArg (· + (u + v)) hzv
                simpa [add_assoc, add_comm, add_left_comm] using this.symm
              rw [this]; simp
            rw [val_add_mod_seven, Nat.add_mod, val_add_mod_seven] at h0
            omega
        dsimp only [side]
        rw [ite_eq_left_iff.mpr (fun h => (h hu0).elim), ite_eq_left_iff.mpr (fun h => (h hv0).elim)]
        simp only [ne_eq, decide_eq_decide]
        have hu_r : u.val % 7 = 1 ∨ u.val % 7 = 2 ∨ u.val % 7 = 3 ∨
            u.val % 7 = 4 ∨ u.val % 7 = 5 ∨ u.val % 7 = 6 := by omega
        rcases hu_r with hr1 | hr2 | hr3 | hr4 | hr5 | hr6 <;>
          rcases hmod_cases with hm1 | hm2 | hm3 <;> omega
      · -- `u ∈ A₀, v ∈ Ts`: impossible! `-(u + v) ∈ A₀` and distinct from `u, v`.
        exfalso
        push Not at hv0
        have hneg_mod : (-(u + v)).val % 7 ≠ 0 := by
          rw [val_neg_mod_seven, val_add_mod_seven]; omega
        rcases hz with hnotS | hzu | hzv
        · exact hnotS (Finset.mem_union_left Ts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg_mod⟩))
        · have h0 : (u + u + v).val % 7 = 0 := by
            have : u + u + v = 0 := by
              have := congrArg (· + (u + v)) hzu
              simpa [add_assoc, add_comm, add_left_comm] using this.symm
            rw [this]; simp
          rw [val_add_mod_seven, Nat.add_mod, val_add_mod_seven] at h0
          omega
        · rw [hzv] at hneg_mod
          exact hneg_mod hv0
    · by_cases hv0 : v.val % 7 ≠ 0
      · -- `u ∈ Ts, v ∈ A₀`: symmetric, impossible!
        exfalso
        push Not at hu0
        have hneg_mod : (-(u + v)).val % 7 ≠ 0 := by
          rw [val_neg_mod_seven, val_add_mod_seven]; omega
        rcases hz with hnotS | hzu | hzv
        · exact hnotS (Finset.mem_union_left Ts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg_mod⟩))
        · rw [hzu] at hneg_mod
          exact hneg_mod hu0
        · have h0 : (u + v + v).val % 7 = 0 := by
            have : u + v + v = 0 := by
              have := congrArg (· + (u + v)) hzv
              simpa [add_assoc, add_comm, add_left_comm] using this.symm
            rw [this]; simp
          rw [val_add_mod_seven, Nat.add_mod, val_add_mod_seven] at h0
          omega
      · -- Both `u, v ∈ Ts`: apply `adjSet_bipartite`.
        push Not at hu0 hv0
        have huT : u ∈ Ts := by
          rcases Finset.mem_union.mp hu with hA | hT
          · exact ((Finset.mem_filter.mp hA).2 hu0).elim
          · exact hT
        have hvT : v ∈ Ts := by
          rcases Finset.mem_union.mp hv with hA | hT
          · exact ((Finset.mem_filter.mp hA).2 hv0).elim
          · exact hT
        have hzT : -(u + v) ∉ Ts ∨ -(u + v) = u ∨ -(u + v) = v := by
          rcases hz with hnotS | hzu | hzv
          · exact Or.inl (fun hT => hnotS (Finset.mem_union_right A₀ hT))
          · exact Or.inr (Or.inl hzu)
          · exact Or.inr (Or.inr hzv)
        dsimp only [side]
        rw [ite_eq_right_iff.mpr (fun h => (h hu0).elim), ite_eq_right_iff.mpr (fun h => (h hv0).elim)]
        exact adjSet_bipartite hm hs huT hvT huv hzT
  have hno_clique : ∀ A' : Finset (ℝ × ℝ), A' ⊆ A → A'.card = r →
      ∃ p ∈ A', ∃ q ∈ A', p ≠ q ∧ ¬ IsOrdinaryPair A p q := by
    intro A' hA'_sub hA'_card
    -- Any `r ≥ 3` points contain 3 distinct points `p₁, p₂, p₃ ∈ A'`, two of which share `side`.
    have hge3 : 3 ≤ A'.card := by omega
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < A'.card)
    obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hp₁]; omega : 0 < (A'.erase p₁).card)
    obtain ⟨p₃, hp₃⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hp₂, Finset.card_erase_of_mem hp₁]; omega : 0 < ((A'.erase p₁).erase p₂).card)
    have hp₂' : p₂ ∈ A' := Finset.mem_of_mem_erase hp₂
    have hp₃' : p₃ ∈ A' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp₃)
    have h12 : p₁ ≠ p₂ := (Finset.ne_of_mem_erase hp₂).symm
    have h13 : p₁ ≠ p₃ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp₃)).symm
    have h23 : p₂ ≠ p₃ := (Finset.ne_of_mem_erase hp₃).symm
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (hA'_sub hp₁)
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (hA'_sub hp₂')
    obtain ⟨u₃, hu₃, rfl⟩ := Finset.mem_image.mp (hA'_sub hp₃')
    have hu12 : u₁ ≠ u₂ := fun h => h12 (by rw [h])
    have hu13 : u₁ ≠ u₃ := fun h => h13 (by rw [h])
    have hu23 : u₂ ≠ u₃ := fun h => h23 (by rw [h])
    -- Pigeonhole on 3 Booleans: two of `side u₁, side u₂, side u₃` are equal.
    by_cases heq12 : side u₁ = side u₂
    · exact ⟨φ u₁, hp₁, φ u₂, hp₂', h12, fun h => hbip u₁ u₂ hu₁ hu₂ hu12 h heq12⟩
    · by_cases heq13 : side u₁ = side u₃
      · exact ⟨φ u₁, hp₁, φ u₃, hp₃', h13, fun h => hbip u₁ u₃ hu₁ hu₃ hu13 h heq13⟩
      · have heq23 : side u₂ = side u₃ := by
          cases h1 : side u₁ <;> cases h2 : side u₂ <;> cases h3 : side u₃ <;>
            rw [h1, h2] at heq12 <;> rw [h1, h3] at heq13 <;>
            first | rfl | contradiction
        exact ⟨φ u₂, hp₂', φ u₃, hp₃', h23, fun h => hbip u₂ u₃ hu₂ hu₃ hu23 h heq23⟩
  -- 5. Count ordinary lines: `ord(A) ≥ 3 * m^2 - 3 * m * s ≥ n^2 / 12 - (10/3) * n`.
  let Uset : Finset (ZMod (7 * m)) := Finset.univ.filter fun u =>
    u.val % 7 = 1 ∨ u.val % 7 = 2 ∨ u.val % 7 = 4
  let Hgood : Finset (ZMod (7 * m)) :=
    (Finset.univ.filter fun t : ZMod (7 * m) => t.val % 7 = 0) \ Ts
  let GoodPairs : Finset (ZMod (7 * m) × ZMod (7 * m)) := Uset ×ˢ Hgood
  -- Map `(u, t) ∈ Uset ×ˢ Hgood` to `{φ u, φ (-u - t)} ∈ ordinaryLines A`.
  let pairToLine : ZMod (7 * m) × ZMod (7 * m) → Finset (ℝ × ℝ) :=
    fun ut => {φ ut.1, φ (-ut.1 - ut.2)}
  have hmem_ord : ∀ ut ∈ GoodPairs, pairToLine ut ∈ ordinaryLines A := by
    rintro ⟨u, t⟩ hut
    rcases Finset.mem_product.mp hut with ⟨huU, htH⟩
    have hu_mod : u.val % 7 = 1 ∨ u.val % 7 = 2 ∨ u.val % 7 = 4 := (Finset.mem_filter.mp huU).2
    have ht_mod : t.val % 7 = 0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp htH).1).2
    have ht_notT : t ∉ Ts := (Finset.mem_sdiff.mp htH).2
    set v : ZMod (7 * m) := -u - t
    have hv_mod : v.val % 7 = 6 ∨ v.val % 7 = 5 ∨ v.val % 7 = 3 := by
      have h1 : v = -(u + t) := by dsimp only [v]; ring
      rw [h1, val_neg_mod_seven, val_add_mod_seven]
      omega
    have huS : u ∈ S := Finset.mem_union_left Ts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hvS : v ∈ S := Finset.mem_union_left Ts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have huv : u ≠ v := fun h => by rw [h] at hu_mod; omega
    have hneg_eq : -(u + v) = t := by dsimp only [v]; ring
    have ht_notS : t ∉ S := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hA | hT
      · exact (Finset.mem_filter.mp hA).2 ht_mod
      · exact ht_notT hT
    have hord : IsOrdinaryPair A (φ u) (φ v) :=
      (hord_iff u v huS hvS huv).mpr (Or.inl (by rw [hneg_eq]; exact ht_notS))
    dsimp only [ordinaryLines, pairToLine]
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, Finset.card_pair (fun h => huv (hφ_inj h))⟩, φ u, φ v, rfl, hord⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_image_of_mem φ huS
    · exact Finset.mem_image_of_mem φ hvS
  have hinj_line : Set.InjOn pairToLine (GoodPairs : Set (ZMod (7 * m) × ZMod (7 * m))) := by
    rintro ⟨u₁, t₁⟩ h1 ⟨u₂, t₂⟩ h2 hEq
    have hu₁_mod : u₁.val % 7 = 1 ∨ u₁.val % 7 = 2 ∨ u₁.val % 7 = 4 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
    have hu₂_mod : u₂.val % 7 = 1 ∨ u₂.val % 7 = 2 ∨ u₂.val % 7 = 4 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
    have ht₁_mod : t₁.val % 7 = 0 :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_product.mp h1).2).1).2
    have ht₂_mod : t₂.val % 7 = 0 :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_product.mp h2).2).1).2
    have hv₂_mod : (-u₂ - t₂).val % 7 = 6 ∨ (-u₂ - t₂).val % 7 = 5 ∨ (-u₂ - t₂).val % 7 = 3 := by
      have : -u₂ - t₂ = -(u₂ + t₂) := by ring
      rw [this, val_neg_mod_seven, val_add_mod_seven]; omega
    -- `φ u₁ ∈ {φ u₂, φ (-u₂ - t₂)}` forces `u₁ = u₂` by mod-7 residues!
    have hu1_mem : φ u₁ ∈ pairToLine (u₂, t₂) := by
      rw [← hEq]; simp [pairToLine]
    simp only [pairToLine, Finset.mem_insert, Finset.mem_singleton] at hu1_mem
    have hu_eq : u₁ = u₂ := by
      rcases hu1_mem with h | h
      · exact hφ_inj h
      · have := hφ_inj h
        rw [this] at hu₁_mod
        omega
    subst hu_eq
    have hv1_mem : φ (-u₁ - t₁) ∈ pairToLine (u₁, t₂) := by
      rw [← hEq]; simp [pairToLine]
    simp only [pairToLine, Finset.mem_insert, Finset.mem_singleton] at hv1_mem
    have hv_eq : -u₁ - t₁ = -u₁ - t₂ := by
      rcases hv1_mem with h | h
      · have h' := hφ_inj h
        have hv₁_mod : (-u₁ - t₁).val % 7 = 6 ∨ (-u₁ - t₁).val % 7 = 5 ∨ (-u₁ - t₁).val % 7 = 3 := by
          have : -u₁ - t₁ = -(u₁ + t₁) := by ring
          rw [this, val_neg_mod_seven, val_add_mod_seven]; omega
        rw [h'] at hv₁_mod; omega
      · exact hφ_inj h
    have ht_eq : t₁ = t₂ := by
      have := congrArg (fun x => -u₁ - x) hv_eq
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    rw [ht_eq]
  -- Compute `GoodPairs.card = 3 * m * (m - s)`.
  have hcard_U : Uset.card = 3 * m := by
    let rOf : Fin 3 → ℕ := fun j => if j.val = 0 then 1 else if j.val = 1 then 2 else 4
    let g : Fin m × Fin 3 → ZMod (7 * m) := fun x =>
      ((x.1.val * 7 + rOf x.2 : ℕ) : ZMod (7 * m))
    have hrOf_lt : ∀ j : Fin 3, rOf j < 7 := by
      intro j; dsimp only [rOf]; split_ifs <;> omega
    have hg_val : ∀ x : Fin m × Fin 3, (g x).val = x.1.val * 7 + rOf x.2 := by
      intro x
      dsimp only [g]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
      have hi := x.1.isLt
      have hrj := hrOf_lt x.2
      omega
    have hg_inj : Function.Injective g := by
      intro x y hij
      have hval := congrArg ZMod.val hij
      rw [hg_val x, hg_val y] at hval
      have hx2 := x.2.isLt
      have hy2 := y.2.isLt
      have hrx := hrOf_lt x.2
      have hry := hrOf_lt y.2
      have hr_eq : rOf x.2 = rOf y.2 := by omega
      have h1_eq : x.1 = y.1 := Fin.ext (by omega)
      have h2_eq : x.2 = y.2 := by
        apply Fin.ext
        dsimp only [rOf] at hr_eq
        split_ifs at hr_eq <;> omega
      exact Prod.ext h1_eq h2_eq
    have himg : Uset = Finset.univ.image g := by
      ext u
      simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hmod
        have hq_lt : u.val / 7 < m := by have := u.val_lt; omega
        rcases hmod with h1 | h2 | h4
        · refine ⟨(⟨u.val / 7, hq_lt⟩, ⟨0, by omega⟩), ?_⟩
          dsimp only [g, rOf]
          have : u.val / 7 * 7 + 1 = u.val := by omega
          simp [this]
        · refine ⟨(⟨u.val / 7, hq_lt⟩, ⟨1, by omega⟩), ?_⟩
          dsimp only [g, rOf]
          have : u.val / 7 * 7 + 2 = u.val := by omega
          simp [this]
        · refine ⟨(⟨u.val / 7, hq_lt⟩, ⟨2, by omega⟩), ?_⟩
          dsimp only [g, rOf]
          have : u.val / 7 * 7 + 4 = u.val := by omega
          simp [this]
      · rintro ⟨x, rfl⟩
        rw [hg_val x]
        dsimp only [rOf]
        split_ifs <;> omega
    rw [himg, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    ring
  have hcard_Hgood : Hgood.card = m - s := by
    dsimp only [Hgood]
    have hsub : Ts ⊆ Finset.univ.filter fun t : ZMod (7 * m) => t.val % 7 = 0 := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_seven_of_mem_adjSet hm ht⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard_H, card_adjSet hm hs]
  have hord_nat : 3 * m * (m - s) ≤ (ordinaryLines A).card := by
    have h1 : (GoodPairs.image pairToLine).card ≤ (ordinaryLines A).card :=
      Finset.card_le_card (Finset.image_subset_iff.mpr hmem_ord)
    rw [Finset.card_image_of_injOn hinj_line, Finset.card_product, hcard_U, hcard_Hgood] at h1
    exact h1
  -- Final real algebra: `n^2 / 12 - (10/3) * n ≤ 3 * m * (m - s)`.
  have hreal_bound : (n : ℝ) ^ 2 / 12 - (10 : ℝ) / 3 * (n : ℝ) ≤ ((ordinaryLines A).card : ℝ) := by
    have h1 : ((3 * m * (m - s) : ℕ) : ℝ) ≤ ((ordinaryLines A).card : ℝ) := by exact_mod_cast hord_nat
    have hcast : ((3 * m * (m - s) : ℕ) : ℝ) = 3 * (m : ℝ) * ((m : ℝ) - (s : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : s ≤ m)]
      norm_num
    rw [hcast] at h1
    have hn_r : (n : ℝ) = 6 * (m : ℝ) + (s : ℝ) := by exact_mod_cast hn_eq.symm
    have hs_r : (s : ℝ) ≤ 5 := by exact_mod_cast hs
    have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := by positivity
    have hm_r : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  exact ⟨A, hcard_A, hno_k, hno_clique, hreal_bound⟩

/-- **Direct negative resolution of Erdős's `o(n²)` conjecture (JSP-000799 / Erdős #960):**
    For all `r ≥ 3` and `k ≥ 4`, it is FALSE that every `n`-point planar set with no `k`
    collinear points and no ordinary `K_r` determines `o(n²)` ordinary lines. -/
theorem erdos_960_not_little_o (r k : ℕ) (hr : 3 ≤ r) (hk : 4 ≤ k) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        ∀ A : Finset (ℝ × ℝ),
          A.card = n →
          (∀ p q : ℝ × ℝ, p ≠ q → ∀ L : Finset (ℝ × ℝ), L ⊆ A →
            (∀ x ∈ L, Collinear3 p q x) → L.card < k) →
          (∀ A' : Finset (ℝ × ℝ), A' ⊆ A → A'.card = r →
            ∃ p ∈ A', ∃ q ∈ A', p ≠ q ∧ ¬ IsOrdinaryPair A p q) →
          ((ordinaryLines A).card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 24) (by norm_num)
  set n := max N 100
  obtain ⟨A, hcard, hnok, hnocliq, hlb⟩ := erdos_960_lower_bound r k n hr hk (by omega)
  have hub := hN n (le_max_left N 100) A hcard hnok hnocliq
  have hn_r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N 100
  nlinarith

end JSP000799
