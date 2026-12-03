import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Compactness.Compact
import JSPProofs.JSP000888
import JSPProofs.JSP000528_RotSys
import JSPProofs.JSP000528_Uncross
import JSPProofs.JSP000528_Poly

/-!
# JSP-000528 Part 2b — Circular-Arc Simple Crossing Lemma

This module proves `circular_arc_simple_crossing_lemma`:
any simple graph `G` on `Q ⊂ ℝ²` whose edges are realized by open-disjoint circular arcs drawn on
a finite family `𝒞` of circles satisfies
`|E(G)|³ ≤ 64 |Q|² |𝒞|² + 64 |Q|³`,
by subdividing the circular arcs outside tiny balls around `Q ∪ (circle intersections)` and
replacing each intersection ball by disjoint angular-sector annulus segments plus general-position
perturbed chords, then invoking `polygonal_arrangement_crossing_lemma`.
-/

namespace JSP000528

open scoped BigOperators
open JSP000888

/-! ## Section 1: Elementary Circle, Chord, Annulus, and Compactness Helpers -/

/-- Closed line segment between `a` and `b`. -/
def closedSeg (a b : P2) : Set P2 :=
  {p | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)}

lemma openSeg_subset_closedSeg (a b : P2) : openSeg a b ⊆ closedSeg a b := by
  rintro p ⟨t, ht0, ht1, rfl⟩
  exact ⟨t, le_of_lt ht0, le_of_lt ht1, rfl⟩

lemma left_mem_closedSeg (a b : P2) : a ∈ closedSeg a b :=
  ⟨0, le_rfl, zero_le_one, by ext <;> ring⟩

lemma right_mem_closedSeg (a b : P2) : b ∈ closedSeg a b :=
  ⟨1, zero_le_one, le_rfl, by ext <;> ring⟩

/-- Exact trigonometric identity for the signed area of three points on a circle `C`. -/
lemma circle2_cross2_chord (C : Circle2) (a b θ : ℝ) :
    cross2 (sub2 (C.pt b) (C.pt a)) (sub2 (C.pt θ) (C.pt a)) =
      4 * C.radius ^ 2 * Real.sin ((b - a) / 2) * Real.sin ((θ - a) / 2) * Real.sin ((θ - b) / 2) := by
  have hraw : cross2 (sub2 (C.pt b) (C.pt a)) (sub2 (C.pt θ) (C.pt a)) =
      C.radius ^ 2 * (Real.sin (θ - b) - Real.sin (θ - a) + Real.sin (b - a)) := by
    unfold Circle2.pt cross2 sub2
    have h1 := Real.sin_sub θ b
    have h2 := Real.sin_sub θ a
    have h3 := Real.sin_sub b a
    nlinarith
  rw [hraw]
  have htrig : Real.sin (θ - b) - Real.sin (θ - a) + Real.sin (b - a) =
      4 * Real.sin ((b - a) / 2) * Real.sin ((θ - a) / 2) * Real.sin ((θ - b) / 2) := by
    have hs1 : Real.sin (θ - b) - Real.sin (θ - a) =
        2 * Real.sin (-(b - a) / 2) * Real.cos (θ - (a + b) / 2) := by
      have := Real.sin_sub_sin (θ - b) (θ - a)
      have h1 : (θ - b + (θ - a)) / 2 = θ - (a + b) / 2 := by ring
      have h2 : (θ - b - (θ - a)) / 2 = -(b - a) / 2 := by ring
      rw [h1, h2] at this; linarith
    have hs1' : Real.sin (-(b - a) / 2) = -Real.sin ((b - a) / 2) := by
      have : -(b - a) / 2 = -((b - a) / 2) := by ring
      rw [this, Real.sin_neg]
    have hs2 : Real.sin (b - a) = 2 * Real.sin ((b - a) / 2) * Real.cos ((b - a) / 2) := by
      have := Real.sin_two_mul ((b - a) / 2)
      have h1 : 2 * ((b - a) / 2) = b - a := by ring
      rw [h1] at this; exact this
    have hc : Real.cos ((b - a) / 2) - Real.cos (θ - (a + b) / 2) =
        2 * Real.sin ((θ - a) / 2) * Real.sin ((θ - b) / 2) := by
      have := Real.cos_sub_cos ((b - a) / 2) (θ - (a + b) / 2)
      have h1 : ((b - a) / 2 + (θ - (a + b) / 2)) / 2 = (θ - a) / 2 := by ring
      have h2 : ((b - a) / 2 - (θ - (a + b) / 2)) / 2 = -((θ - b) / 2) := by ring
      rw [h1, h2, Real.sin_neg] at this; linarith
    calc Real.sin (θ - b) - Real.sin (θ - a) + Real.sin (b - a)
        = (Real.sin (θ - b) - Real.sin (θ - a)) + Real.sin (b - a) := by ring
      _ = 2 * (-Real.sin ((b - a) / 2)) * Real.cos (θ - (a + b) / 2) +
          2 * Real.sin ((b - a) / 2) * Real.cos ((b - a) / 2) := by rw [hs1, hs1', hs2]
      _ = 2 * Real.sin ((b - a) / 2) * (Real.cos ((b - a) / 2) - Real.cos (θ - (a + b) / 2)) := by ring
      _ = 2 * Real.sin ((b - a) / 2) * (2 * Real.sin ((θ - a) / 2) * Real.sin ((θ - b) / 2)) := by rw [hc]
      _ = 4 * Real.sin ((b - a) / 2) * Real.sin ((θ - a) / 2) * Real.sin ((θ - b) / 2) := by ring
  rw [htrig]; ring

/-- Two non-interleaving chords on the same circle have disjoint open segments. -/
lemma circle2_chords_disjoint_same (C : Circle2) {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (hsep : b₁ ≤ a₂) (hspan : b₂ - a₁ < 2 * Real.pi) :
    Disjoint (openSeg (C.pt a₁) (C.pt b₁)) (openSeg (C.pt a₂) (C.pt b₂)) := by
  rw [Set.disjoint_left]
  rintro p ⟨t, ht0, ht1, hp1⟩ ⟨s, hs0, hs1, hp2⟩
  have hf_zero : cross2 (sub2 (C.pt b₁) (C.pt a₁)) (sub2 p (C.pt a₁)) = 0 := by
    rw [hp1]; unfold cross2 sub2; ring
  have hf_lin : cross2 (sub2 (C.pt b₁) (C.pt a₁)) (sub2 p (C.pt a₁)) =
      (1 - s) * cross2 (sub2 (C.pt b₁) (C.pt a₁)) (sub2 (C.pt a₂) (C.pt a₁)) +
      s * cross2 (sub2 (C.pt b₁) (C.pt a₁)) (sub2 (C.pt b₂) (C.pt a₁)) := by
    rw [hp2]; unfold cross2 sub2; ring
  have hr2 : 0 < C.radius ^ 2 := sq_pos_of_pos C.radius_pos
  have hsin_ba : 0 < Real.sin ((b₁ - a₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hfa2 : 0 ≤ cross2 (sub2 (C.pt b₁) (C.pt a₁)) (sub2 (C.pt a₂) (C.pt a₁)) := by
    rw [circle2_cross2_chord]
    have h1' : 0 < Real.sin ((a₂ - a₁) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h2' : 0 ≤ Real.sin ((a₂ - b₁) / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    positivity
  have hfb2 : 0 < cross2 (sub2 (C.pt b₁) (C.pt a₁)) (sub2 (C.pt b₂) (C.pt a₁)) := by
    rw [circle2_cross2_chord]
    have h1' : 0 < Real.sin ((b₂ - a₁) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h2' : 0 < Real.sin ((b₂ - b₁) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  nlinarith

/-- No point on `C` other than `C.pt a` and `C.pt b` lies on the open chord `openSeg (C.pt a) (C.pt b)`. -/
lemma circle2_pt_notMem_openSeg_chord (C : Circle2) {a b θ : ℝ}
    (hab : a < b) (hspan : b - a < 2 * Real.pi)
    (hne1 : C.pt θ ≠ C.pt a) (hne2 : C.pt θ ≠ C.pt b) :
    C.pt θ ∉ openSeg (C.pt a) (C.pt b) := by
  rintro ⟨t, ht0, ht1, hp⟩
  have hzero : cross2 (sub2 (C.pt b) (C.pt a)) (sub2 (C.pt θ) (C.pt a)) = 0 := by
    rw [hp]; unfold cross2 sub2; ring
  rw [circle2_cross2_chord] at hzero
  have hr2 : C.radius ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos C.radius_pos)
  have hsin_ba : Real.sin ((b - a) / 2) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hor : Real.sin ((θ - a) / 2) = 0 ∨ Real.sin ((θ - b) / 2) = 0 := by
    rcases mul_eq_zero.mp hzero with h1 | h2
    · rcases mul_eq_zero.mp h1 with h1a | h1b
      · exfalso
        rcases mul_eq_zero.mp h1a with h1aa | h1ab
        · exact absurd h1aa (mul_ne_zero (by norm_num) hr2)
        · exact hsin_ba h1ab
      · exact Or.inl h1b
    · exact Or.inr h2
  rcases hor with h | h
  · apply hne1
    have hd := C.distSq_pt a θ
    rw [h] at hd
    have hd0 : distSq2 (C.pt a) (C.pt θ) = 0 := by linarith
    exact (distSq2_eq_zero.mp hd0).symm
  · apply hne2
    have hd := C.distSq_pt b θ
    rw [h] at hd
    have hd0 : distSq2 (C.pt b) (C.pt θ) = 0 := by linarith
    exact (distSq2_eq_zero.mp hd0).symm

/-- Every point on the open chord of a circle `∂B(w, r)` lies strictly inside `B(w, r)`. -/
lemma openSeg_chord_distSq_lt {w a b : P2} {r : ℝ}
    (ha : distSq2 a w = r ^ 2) (hb : distSq2 b w = r ^ 2) (hne : a ≠ b)
    {p : P2} (hp : p ∈ openSeg a b) : distSq2 p w < r ^ 2 := by
  rcases hp with ⟨t, ht0, ht1, rfl⟩
  have hid : distSq2 ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) w =
      (1 - t) * distSq2 a w + t * distSq2 b w - t * (1 - t) * distSq2 a b := by
    unfold distSq2 normSq2 sub2; ring
  rw [hid, ha, hb]
  have hpos : 0 < distSq2 a b := distSq2_pos hne
  have hterm : 0 < t * (1 - t) * distSq2 a b := mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) hpos
  linarith

/-- Every point on a closed segment between two points at distance `≤ r` from `w` has distance `≤ r`. -/
lemma closedSeg_distSq_le {w a b : P2} {r : ℝ}
    (ha : distSq2 a w ≤ r ^ 2) (hb : distSq2 b w ≤ r ^ 2)
    {p : P2} (hp : p ∈ closedSeg a b) : distSq2 p w ≤ r ^ 2 := by
  rcases hp with ⟨t, ht0, ht1, rfl⟩
  have hid : distSq2 ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) w =
      (1 - t) * distSq2 a w + t * distSq2 b w - t * (1 - t) * distSq2 a b := by
    unfold distSq2 normSq2 sub2; ring
  rw [hid]
  have hnn : 0 ≤ distSq2 a b := distSq2_nonneg a b
  have h1 : (1 - t) * distSq2 a w ≤ (1 - t) * r ^ 2 := mul_le_mul_of_nonneg_left ha (by linarith)
  have h2 : t * distSq2 b w ≤ t * r ^ 2 := mul_le_mul_of_nonneg_left hb ht0
  have h3 : 0 ≤ t * (1 - t) * distSq2 a b := mul_nonneg (mul_nonneg ht0 (by linarith)) hnn
  linarith

/-- Radial open segment `openSeg w u` with `‖u - w‖ = r > 0` lies strictly inside `B(w, r) \ {w}`. -/
lemma openSeg_radial_distSq {w u : P2} {r : ℝ} (hr : 0 < r) (hu : distSq2 u w = r ^ 2)
    {p : P2} (hp : p ∈ openSeg w u) : 0 < distSq2 p w ∧ distSq2 p w < r ^ 2 := by
  rcases hp with ⟨t, ht0, ht1, rfl⟩
  have heq : distSq2 ((1 - t) * w.1 + t * u.1, (1 - t) * w.2 + t * u.2) w = t ^ 2 * distSq2 u w := by
    unfold distSq2 normSq2 sub2; ring
  rw [heq, hu]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have ht2 : t ^ 2 < 1 := by nlinarith
  exact ⟨mul_pos (sq_pos_of_pos ht0) hr2, by nlinarith⟩

/-- Two radial open segments from `w` to distinct points on `∂B(w, r)` are disjoint. -/
lemma openSeg_radial_disjoint {w u₁ u₂ : P2} {r : ℝ} (hr : 0 < r)
    (h1 : distSq2 u₁ w = r ^ 2) (h2 : distSq2 u₂ w = r ^ 2) (hne : u₁ ≠ u₂) :
    Disjoint (openSeg w u₁) (openSeg w u₂) := by
  rw [Set.disjoint_left]
  rintro p ⟨t, ht0, ht1, hp1⟩ ⟨s, hs0, hs1, hp2⟩
  have heq1 : distSq2 p w = t ^ 2 * r ^ 2 := by
    rw [hp1, ← h1]; unfold distSq2 normSq2 sub2; ring
  have heq2 : distSq2 p w = s ^ 2 * r ^ 2 := by
    rw [hp2, ← h2]; unfold distSq2 normSq2 sub2; ring
  have hts : t = s := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have hsq : t ^ 2 = s ^ 2 := mul_right_cancel₀ (ne_of_gt hr2) (heq1.symm.trans heq2)
    nlinarith
  subst hts
  apply hne
  have h1' : (1 - t) * w.1 + t * u₁.1 = (1 - t) * w.1 + t * u₂.1 := congrArg Prod.fst (hp1.symm.trans hp2)
  have h2' : (1 - t) * w.2 + t * u₁.2 = (1 - t) * w.2 + t * u₂.2 := congrArg Prod.snd (hp1.symm.trans hp2)
  exact Prod.ext (mul_left_cancel₀ (ne_of_gt ht0) (by linarith))
                 (mul_left_cancel₀ (ne_of_gt ht0) (by linarith))

/-- Triangle inequality for `Real.sqrt (distSq2 _ _)`. -/
lemma sqrt_distSq2_triangle (a b c : P2) :
    Real.sqrt (distSq2 a c) ≤ Real.sqrt (distSq2 a b) + Real.sqrt (distSq2 b c) := by
  have hnn1 : 0 ≤ Real.sqrt (distSq2 a b) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ Real.sqrt (distSq2 b c) := Real.sqrt_nonneg _
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  set u := sub2 a b
  set v := sub2 b c
  have hcs : dot2 u v ≤ Real.sqrt (normSq2 u) * Real.sqrt (normSq2 v) := by
    have hsq : (dot2 u v) ^ 2 ≤ normSq2 u * normSq2 v := by
      unfold dot2 normSq2
      nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
    have h1 : (dot2 u v) ^ 2 ≤ (Real.sqrt (normSq2 u) * Real.sqrt (normSq2 v)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (normSq2_nonneg u), Real.sq_sqrt (normSq2_nonneg v)]
      exact hsq
    have hnn : 0 ≤ Real.sqrt (normSq2 u) * Real.sqrt (normSq2 v) := by positivity
    nlinarith
  have hac : distSq2 a c = normSq2 u + 2 * dot2 u v + normSq2 v := by
    unfold distSq2 u v normSq2 dot2 sub2; ring
  have hab : distSq2 a b = normSq2 u := rfl
  have hbc : distSq2 b c = normSq2 v := rfl
  rw [hac, hab, hbc]
  have hsq1 : (Real.sqrt (normSq2 u)) ^ 2 = normSq2 u := Real.sq_sqrt (normSq2_nonneg u)
  have hsq2 : (Real.sqrt (normSq2 v)) ^ 2 = normSq2 v := Real.sq_sqrt (normSq2_nonneg v)
  nlinarith

/-- Point at radius `r` and angle `φ` from `w`. -/
noncomputable def annPt (w : P2) (r φ : ℝ) : P2 :=
  (w.1 + r * Real.cos φ, w.2 + r * Real.sin φ)

lemma distSq2_annPt (w : P2) (r φ : ℝ) : distSq2 (annPt w r φ) w = r ^ 2 := by
  unfold annPt distSq2 normSq2 sub2
  have hcs := Real.cos_sq_add_sin_sq φ
  nlinarith

/-- An annulus segment connecting `∂B(w, ρ)` to `∂B(w, ρ/2)` with angle difference `< π/3`
stays strictly inside the open annulus `{p | (ρ/2)² < ‖p - w‖² < ρ²}`. -/
lemma openSeg_annulus_distSq {w : P2} {ρ φ₁ φ₂ : ℝ} (hρ : 0 < ρ)
    (hcos : (1 : ℝ) / 2 < Real.cos (φ₂ - φ₁))
    {p : P2} (hp : p ∈ openSeg (annPt w ρ φ₂) (annPt w (ρ / 2) φ₁)) :
    (ρ / 2) ^ 2 < distSq2 p w ∧ distSq2 p w < ρ ^ 2 := by
  rcases hp with ⟨t, ht0, ht1, rfl⟩
  have hexp : distSq2 ((1 - t) * (annPt w ρ φ₂).1 + t * (annPt w (ρ / 2) φ₁).1,
                       (1 - t) * (annPt w ρ φ₂).2 + t * (annPt w (ρ / 2) φ₁).2) w =
      ((1 - t) ^ 2 + t ^ 2 / 4 + t * (1 - t) * Real.cos (φ₂ - φ₁)) * ρ ^ 2 := by
    unfold annPt distSq2 normSq2 sub2
    have h1 := Real.cos_sq_add_sin_sq φ₂
    have h2 := Real.cos_sq_add_sin_sq φ₁
    rw [Real.cos_sub]
    linear_combination ((1 - t) * ρ) ^ 2 * h1 + (t * (ρ / 2)) ^ 2 * h2
  rw [hexp]
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hcos1 : Real.cos (φ₂ - φ₁) ≤ 1 := Real.cos_le_one _
  constructor
  · have hlow : (1 : ℝ) / 4 < (1 - t) ^ 2 + t ^ 2 / 4 + t * (1 - t) * Real.cos (φ₂ - φ₁) := by
      have : t * (1 - t) * (1 / 2) < t * (1 - t) * Real.cos (φ₂ - φ₁) :=
        mul_lt_mul_of_pos_left hcos (by nlinarith)
      nlinarith
    nlinarith
  · have hhi : (1 - t) ^ 2 + t ^ 2 / 4 + t * (1 - t) * Real.cos (φ₂ - φ₁) < 1 := by
      have : t * (1 - t) * Real.cos (φ₂ - φ₁) ≤ t * (1 - t) * 1 :=
        mul_le_mul_of_nonneg_left hcos1 (by nlinarith)
      nlinarith
    nlinarith

/-- Two closed annulus segments in separated angular cones around `w` are disjoint. -/
lemma closedSeg_annulus_disjoint {w : P2} {r₁ r₂ α β φa φa' φb φb' ε : ℝ}
    (hr1 : 0 < r₁) (hr2 : 0 < r₂)
    (hε0 : 0 < ε) (hε_lt : ε < Real.pi / 4)
    (ha1 : |φa - α| < ε) (ha2 : |φa' - α| < ε)
    (hb1 : |φb - β| < ε) (hb2 : |φb' - β| < ε)
    (hsep : Real.cos (α - β) ≤ Real.cos (2 * ε)) :
    Disjoint (closedSeg (annPt w r₂ φa) (annPt w r₁ φa'))
             (closedSeg (annPt w r₂ φb) (annPt w r₁ φb')) := by
  have hcos_pos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  -- Helper: any convex combination of `annPt w r₂ φ` and `annPt w r₁ φ'` with `|φ - γ|, |φ' - γ| < ε`
  -- satisfies `dot2 (p - w) (cos γ, sin γ) > cos ε * √(normSq2 (p - w))`!
  have hcone : ∀ (γ φ₁ φ₂ : ℝ), |φ₁ - γ| < ε → |φ₂ - γ| < ε →
      ∀ p ∈ closedSeg (annPt w r₂ φ₁) (annPt w r₁ φ₂),
        Real.cos ε * Real.sqrt (normSq2 (sub2 p w)) <
          dot2 (sub2 p w) (Real.cos γ, Real.sin γ) := by
    rintro γ φ₁ φ₂ h1 h2 p ⟨t, ht0, ht1, rfl⟩
    have hc1 : Real.cos ε < Real.cos (φ₁ - γ) := by
      rw [← Real.cos_abs (φ₁ - γ)]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith⟩ ⟨le_of_lt hε0, by linarith⟩ h1
    have hc2 : Real.cos ε < Real.cos (φ₂ - γ) := by
      rw [← Real.cos_abs (φ₂ - γ)]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith⟩ ⟨le_of_lt hε0, by linarith⟩ h2
    have hdot : dot2 (sub2 ((1 - t) * (annPt w r₂ φ₁).1 + t * (annPt w r₁ φ₂).1,
                            (1 - t) * (annPt w r₂ φ₁).2 + t * (annPt w r₁ φ₂).2) w)
                     (Real.cos γ, Real.sin γ) =
        (1 - t) * r₂ * Real.cos (φ₁ - γ) + t * r₁ * Real.cos (φ₂ - γ) := by
      unfold annPt dot2 sub2
      rw [Real.cos_sub, Real.cos_sub]; ring
    have hnorm : Real.sqrt (normSq2 (sub2 ((1 - t) * (annPt w r₂ φ₁).1 + t * (annPt w r₁ φ₂).1,
                                           (1 - t) * (annPt w r₂ φ₁).2 + t * (annPt w r₁ φ₂).2) w)) ≤
        (1 - t) * r₂ + t * r₁ := by
      rw [Real.sqrt_le_iff]
      refine ⟨by nlinarith, ?_⟩
      have hexp : normSq2 (sub2 ((1 - t) * (annPt w r₂ φ₁).1 + t * (annPt w r₁ φ₂).1,
                                 (1 - t) * (annPt w r₂ φ₁).2 + t * (annPt w r₁ φ₂).2) w) =
          ((1 - t) * r₂) ^ 2 + (t * r₁) ^ 2 +
            2 * ((1 - t) * r₂) * (t * r₁) * Real.cos (φ₁ - φ₂) := by
        unfold annPt normSq2 sub2
        have hcs1 := Real.cos_sq_add_sin_sq φ₁
        have hcs2 := Real.cos_sq_add_sin_sq φ₂
        rw [Real.cos_sub]
        linear_combination ((1 - t) * r₂) ^ 2 * hcs1 + (t * r₁) ^ 2 * hcs2
      rw [hexp]
      have hle1 : Real.cos (φ₁ - φ₂) ≤ 1 := Real.cos_le_one _
      have hnn : 0 ≤ ((1 - t) * r₂) * (t * r₁) :=
        mul_nonneg (mul_nonneg (by linarith) (le_of_lt hr2)) (mul_nonneg ht0 (le_of_lt hr1))
      nlinarith
    rw [hdot]
    have hstrict : ((1 - t) * r₂ + t * r₁) * Real.cos ε <
        (1 - t) * r₂ * Real.cos (φ₁ - γ) + t * r₁ * Real.cos (φ₂ - γ) := by
      by_cases ht_eq : t = 0
      · subst ht_eq; simp only [sub_zero, one_mul, zero_mul, add_zero]
        exact mul_lt_mul_of_pos_left hc1 hr2
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        have ha_le : (1 - t) * r₂ * Real.cos ε ≤ (1 - t) * r₂ * Real.cos (φ₁ - γ) :=
          mul_le_mul_of_nonneg_left (le_of_lt hc1) (by nlinarith)
        have hb_lt : t * r₁ * Real.cos ε < t * r₁ * Real.cos (φ₂ - γ) :=
          mul_lt_mul_of_pos_left hc2 (mul_pos ht_pos hr1)
        linarith
    have hmul := mul_le_mul_of_nonneg_left hnorm (le_of_lt hcos_pos)
    linarith
  rw [Set.disjoint_left]
  intro p hpa hpb
  have h1 := hcone α φa φa' ha1 ha2 p hpa
  have h2 := hcone β φb φb' hb1 hb2 p hpb
  set v := sub2 p w
  set va : P2 := (Real.cos α, Real.sin α)
  set vb : P2 := (Real.cos β, Real.sin β)
  set vs : P2 := (va.1 + vb.1, va.2 + vb.2)
  have hsum_gt : 2 * Real.cos ε * Real.sqrt (normSq2 v) < dot2 v vs := by
    have : dot2 v vs = dot2 v va + dot2 v vb := by unfold dot2 vs; ring
    linarith
  have hcs : (dot2 v vs) ^ 2 ≤ normSq2 v * normSq2 vs := by
    unfold dot2 normSq2; nlinarith [sq_nonneg (v.1 * vs.2 - v.2 * vs.1)]
  have hvs_le : normSq2 vs ≤ 4 * (Real.cos ε) ^ 2 := by
    have heq : normSq2 vs = 2 + 2 * Real.cos (α - β) := by
      unfold normSq2 vs va vb
      have h1' := Real.cos_sq_add_sin_sq α
      have h2' := Real.cos_sq_add_sin_sq β
      have h3' := Real.cos_sub α β
      nlinarith
    have h2c : 2 + 2 * Real.cos (2 * ε) = 4 * (Real.cos ε) ^ 2 := by
      have h1' := Real.cos_two_mul ε
      have h2' := Real.cos_sq_add_sin_sq ε
      linarith
    linarith
  have hlhs_nn : 0 ≤ 2 * Real.cos ε * Real.sqrt (normSq2 v) := by positivity
  have hsq_lt : (2 * Real.cos ε * Real.sqrt (normSq2 v)) ^ 2 < (dot2 v vs) ^ 2 := by
    nlinarith
  have hsq_eq : (2 * Real.cos ε * Real.sqrt (normSq2 v)) ^ 2 =
      4 * (Real.cos ε) ^ 2 * normSq2 v := by
    rw [mul_pow, Real.sq_sqrt (normSq2_nonneg v)]; ring
  have hv_nn : 0 ≤ normSq2 v := normSq2_nonneg v
  nlinarith

/-- Two intersecting chords of a circle with pairwise distinct endpoints cannot be parallel. -/
lemma circle2_chords_nonpar (Γ : Circle2) {a₁ b₁ a₂ b₂ : P2}
    (ha1 : Γ.mem a₁) (hb1 : Γ.mem b₁) (ha2 : Γ.mem a₂) (_hb2 : Γ.mem b₂)
    (hne1 : a₁ ≠ b₁) (hne12a : a₁ ≠ a₂) (_hne12b : a₁ ≠ b₂) (hne21a : b₁ ≠ a₂) (_hne21b : b₁ ≠ b₂)
    (_hne2 : a₂ ≠ b₂)
    (hinter : (openSeg a₁ b₁ ∩ openSeg a₂ b₂).Nonempty) :
    cross2 (sub2 b₁ a₁) (sub2 b₂ a₂) ≠ 0 := by
  intro hcr0
  rcases hinter with ⟨p, ⟨t, ht0, ht1, hp1⟩, ⟨s, hs0, hs1, hp2⟩⟩
  -- Both segments lie on the affine line `ℓ` through `a₁` and `b₁`!
  let u := sub2 b₁ a₁
  have hu : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    by_contra h; push Not at h
    exact hne1 (Prod.ext (by unfold u sub2 at h; linarith) (by unfold u sub2 at h; linarith)).symm
  let ℓ : Set P2 := {q | (-u.2) * q.1 + u.1 * q.2 + (u.2 * a₁.1 - u.1 * a₁.2) = 0}
  have hℓ : IsAffineLine ℓ := ⟨-u.2, u.1, u.2 * a₁.1 - u.1 * a₁.2,
    by rcases hu with h | h; exact Or.inr h; exact Or.inl (neg_ne_zero.mpr h), rfl⟩
  have hmem_a1 : a₁ ∈ ℓ := by change _ = 0; ring
  have hmem_b1 : b₁ ∈ ℓ := by change _ = 0; unfold u sub2; ring
  have hmem_p : p ∈ ℓ := by
    change (-u.2) * p.1 + u.1 * p.2 + (u.2 * a₁.1 - u.1 * a₁.2) = 0
    rw [hp1]; unfold u sub2; ring
  have hpar : (-u.2) * (b₂.1 - a₂.1) + u.1 * (b₂.2 - a₂.2) = 0 := by
    unfold cross2 sub2 at hcr0; unfold u sub2; linarith
  have hmem_a2 : a₂ ∈ ℓ := by
    change (-u.2) * a₂.1 + u.1 * a₂.2 + (u.2 * a₁.1 - u.1 * a₁.2) = 0
    have hp2' : (-u.2) * p.1 + u.1 * p.2 + (u.2 * a₁.1 - u.1 * a₁.2) = 0 := hmem_p
    rw [hp2] at hp2'; dsimp only at hp2'
    nlinarith
  obtain ⟨q₁, q₂, hq⟩ := circle2_inter_line_le_two Γ hℓ
  rcases hq a₁ ha1 hmem_a1 with rfl | rfl <;>
  rcases hq b₁ hb1 hmem_b1 with h1 | h1 <;>
  rcases hq a₂ ha2 hmem_a2 with h2 | h2
  · exact hne1 h1.symm
  · exact hne1 h1.symm
  · exact hne12a h2.symm
  · exact hne21a (h1.trans h2.symm)
  · exact hne21a (h1.trans h2.symm)
  · exact hne12a h2.symm
  · exact hne1 h1.symm
  · exact hne1 h1.symm

/-- **General-Position Perturbed Chords on a Circle:**
Given a circle `Γ` and `k` pairs of base angles `(α i, β i)` (`i : Fin k`) with all `2k` angles
pairwise separated by `2ε` (`0 < ε < π / 4`), we can keep each `α i` fixed and perturb each `β i`
to `β' i ∈ (β i - ε, β i + ε)` so that NO three distinct chords `openSeg (Γ.pt (α i)) (Γ.pt (β' i))`
are concurrent! -/
lemma exists_general_pos_chords (Γ : Circle2) (k : ℕ) (α β : Fin k → ℝ) (ε : ℝ)
    (hε0 : 0 < ε) (hε_lt : ε < Real.pi / 4)
    (hsep_aa : ∀ i j : Fin k, i ≠ j → Real.cos (α i - α j) ≤ Real.cos (2 * ε))
    (hsep_bb : ∀ i j : Fin k, i ≠ j → Real.cos (β i - β j) ≤ Real.cos (2 * ε))
    (hsep_ab : ∀ i j : Fin k, Real.cos (α i - β j) ≤ Real.cos (2 * ε)) :
    ∃ β' : Fin k → ℝ,
      (∀ i, |β' i - β i| < ε) ∧
      (∀ i j : Fin k, i ≠ j → Γ.pt (α i) ≠ Γ.pt (α j)) ∧
      (∀ i j : Fin k, i ≠ j → Γ.pt (β' i) ≠ Γ.pt (β' j)) ∧
      (∀ i j : Fin k, Γ.pt (α i) ≠ Γ.pt (β' j)) ∧
      (∀ i₁ i₂ i₃ : Fin k, ∀ p : P2,
        p ∈ openSeg (Γ.pt (α i₁)) (Γ.pt (β' i₁)) →
        p ∈ openSeg (Γ.pt (α i₂)) (Γ.pt (β' i₂)) →
        p ∈ openSeg (Γ.pt (α i₃)) (Γ.pt (β' i₃)) →
        i₁ = i₂ ∨ i₁ = i₃ ∨ i₂ = i₃) := by
  -- Helper: separated angles give distinct points on `Γ`!
  have hpt_ne_of_sep : ∀ θ₁ θ₂ γ₁ γ₂ : ℝ, |θ₁ - γ₁| < ε → |θ₂ - γ₂| < ε →
      Real.cos (γ₁ - γ₂) ≤ Real.cos (2 * ε) → Γ.pt θ₁ ≠ Γ.pt θ₂ := by
    intro θ₁ θ₂ γ₁ γ₂ h1 h2 hsep heq
    have hdisj := closedSeg_annulus_disjoint (w := Γ.center) (r₁ := Γ.radius) (r₂ := Γ.radius)
      Γ.radius_pos Γ.radius_pos hε0 hε_lt h1 h1 h2 h2 hsep
    have hm1 : Γ.pt θ₁ ∈ closedSeg (annPt Γ.center Γ.radius θ₁) (annPt Γ.center Γ.radius θ₁) :=
      left_mem_closedSeg _ _
    have hm2 : Γ.pt θ₂ ∈ closedSeg (annPt Γ.center Γ.radius θ₂) (annPt Γ.center Γ.radius θ₂) :=
      left_mem_closedSeg _ _
    exact Set.disjoint_left.mp hdisj hm1 (heq ▸ hm2)
  -- Helper: two non-parallel open segments intersect in at most 1 point!
  have huniq_inter : ∀ a₁ b₁ a₂ b₂ p q : P2,
      cross2 (sub2 b₁ a₁) (sub2 b₂ a₂) ≠ 0 →
      p ∈ openSeg a₁ b₁ → p ∈ openSeg a₂ b₂ →
      q ∈ openSeg a₁ b₁ → q ∈ openSeg a₂ b₂ → p = q := by
    rintro a₁ b₁ a₂ b₂ p q hcr ⟨t1, _, _, hp1⟩ ⟨s1, _, _, hp2⟩ ⟨t2, _, _, hq1⟩ ⟨s2, _, _, hq2⟩
    have hx : (t1 - t2) * (b₁.1 - a₁.1) = (s1 - s2) * (b₂.1 - a₂.1) := by
      have h1 := congrArg Prod.fst (hp1.symm.trans hp2)
      have h2 := congrArg Prod.fst (hq1.symm.trans hq2)
      dsimp only at h1 h2; linarith
    have hy : (t1 - t2) * (b₁.2 - a₁.2) = (s1 - s2) * (b₂.2 - a₂.2) := by
      have h1 := congrArg Prod.snd (hp1.symm.trans hp2)
      have h2 := congrArg Prod.snd (hq1.symm.trans hq2)
      dsimp only at h1 h2; linarith
    have hdt : (t1 - t2) * cross2 (sub2 b₁ a₁) (sub2 b₂ a₂) = 0 := by
      unfold cross2 sub2
      linear_combination (b₂.2 - a₂.2) * hx - (b₂.1 - a₂.1) * hy
    have ht_eq : t1 = t2 := by
      rcases mul_eq_zero.mp hdt with h | h
      · linarith
      · exact absurd h hcr
    rw [hp1, hq1, ht_eq]
  -- Prove by induction on `k`!
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | succ k ih =>
    let α₀ : Fin k → ℝ := fun i => α i.castSucc
    let β₀ : Fin k → ℝ := fun i => β i.castSucc
    obtain ⟨β₀', hβ₀_near, _, _, _, hno3₀⟩ := ih α₀ β₀
      (fun i j h => hsep_aa i.castSucc j.castSucc (fun heq => h (Fin.castSucc_injective k heq)))
      (fun i j h => hsep_bb i.castSucc j.castSucc (fun heq => h (Fin.castSucc_injective k heq)))
      (fun i j => hsep_ab i.castSucc j.castSucc)
    -- Collect all pairwise intersections of the first `k` chords into a finite set `X_prev`!
    classical
    let pairSet : Finset (Fin k × Fin k) := Finset.univ.filter (fun ij =>
      ij.1 ≠ ij.2 ∧
      (openSeg (Γ.pt (α₀ ij.1)) (Γ.pt (β₀' ij.1)) ∩ openSeg (Γ.pt (α₀ ij.2)) (Γ.pt (β₀' ij.2))).Nonempty)
    let X_prev : Finset P2 := pairSet.attach.image (fun ij =>
      (Finset.mem_filter.mp ij.2).2.2.choose)
    -- Every intersection `x` of two distinct chords among `0..k-1` lies in `X_prev` and strictly inside `Γ`!
    have hX_mem : ∀ i j : Fin k, i ≠ j → ∀ p : P2,
        p ∈ openSeg (Γ.pt (α₀ i)) (Γ.pt (β₀' i)) →
        p ∈ openSeg (Γ.pt (α₀ j)) (Γ.pt (β₀' j)) → p ∈ X_prev := by
      intro i j hij p hp1 hp2
      have hmemP : (i, j) ∈ pairSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, ⟨p, hp1, hp2⟩⟩
      refine Finset.mem_image.mpr ⟨⟨(i, j), hmemP⟩, Finset.mem_attach _ _, ?_⟩
      have hch := (Finset.mem_filter.mp hmemP).2.2.choose_spec
      have hcr : cross2 (sub2 (Γ.pt (β₀' i)) (Γ.pt (α₀ i))) (sub2 (Γ.pt (β₀' j)) (Γ.pt (α₀ j))) ≠ 0 := by
        apply circle2_chords_nonpar Γ (Γ.pt_mem _) (Γ.pt_mem _) (Γ.pt_mem _) (Γ.pt_mem _)
        · exact hpt_ne_of_sep _ _ (α₀ i) (β₀ i) (by simp [hε0]) (hβ₀_near i) (hsep_ab _ _)
        · exact hpt_ne_of_sep _ _ (α₀ i) (α₀ j) (by simp [hε0]) (by simp [hε0])
            (hsep_aa _ _ (fun h => hij (Fin.castSucc_injective k h)))
        · exact hpt_ne_of_sep _ _ (α₀ i) (β₀ j) (by simp [hε0]) (hβ₀_near j) (hsep_ab _ _)
        · exact (hpt_ne_of_sep _ _ (α₀ j) (β₀ i) (by simp [hε0]) (hβ₀_near i) (hsep_ab _ _)).symm
        · exact hpt_ne_of_sep _ _ (β₀ i) (β₀ j) (hβ₀_near i) (hβ₀_near j)
            (hsep_bb _ _ (fun h => hij (Fin.castSucc_injective k h)))
        · exact hpt_ne_of_sep _ _ (α₀ j) (β₀ j) (by simp [hε0]) (hβ₀_near j) (hsep_ab _ _)
        · exact ⟨p, hp1, hp2⟩
      exact huniq_inter _ _ _ _ _ _ hcr hch.1 hch.2 hp1 hp2
    have hX_in : ∀ x ∈ X_prev, distSq2 x Γ.center < Γ.radius ^ 2 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨⟨i, j⟩, hij⟩, _, rfl⟩
      have hch := (Finset.mem_filter.mp hij).2.2.choose_spec
      exact openSeg_chord_distSq_lt (Γ.pt_mem _) (Γ.pt_mem _)
        (hpt_ne_of_sep _ _ (α₀ i) (β₀ i) (by simp [hε0]) (hβ₀_near i) (hsep_ab _ _)) hch.1
    -- For each `x ∈ X_prev`, the line through `a_last := Γ.pt (α (Fin.last k))` and `x` meets `Γ` in ≤ 2 points!
    let a_last : P2 := Γ.pt (α (Fin.last k))
    have hline_bad : ∀ x ∈ X_prev, ∃ q₁ q₂ : P2,
        ∀ b : P2, Γ.mem b → x ∈ openSeg a_last b → b = q₁ ∨ b = q₂ := by
      intro x hx
      have hne_ax : a_last ≠ x := by
        intro heq
        have h1 : distSq2 a_last Γ.center = Γ.radius ^ 2 := Γ.pt_mem _
        have h2 : distSq2 x Γ.center < Γ.radius ^ 2 := hX_in x hx
        rw [heq] at h1; linarith
      let u := sub2 x a_last
      have hu : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
        by_contra h; push Not at h
        exact hne_ax (Prod.ext (by unfold u sub2 at h; linarith) (by unfold u sub2 at h; linarith)).symm
      let ℓ : Set P2 := {q | (-u.2) * q.1 + u.1 * q.2 + (u.2 * a_last.1 - u.1 * a_last.2) = 0}
      have hℓ : IsAffineLine ℓ := ⟨-u.2, u.1, u.2 * a_last.1 - u.1 * a_last.2,
        by rcases hu with h | h; exact Or.inr h; exact Or.inl (neg_ne_zero.mpr h), rfl⟩
      obtain ⟨q₁, q₂, hq⟩ := circle2_inter_line_le_two Γ hℓ
      refine ⟨q₁, q₂, fun b hb hxb => hq b hb ?_⟩
      rcases hxb with ⟨t, ht0, _, hxeq⟩
      change (-u.2) * b.1 + u.1 * b.2 + (u.2 * a_last.1 - u.1 * a_last.2) = 0
      have h1 : x.1 - a_last.1 = t * (b.1 - a_last.1) := by
        have := congrArg Prod.fst hxeq; dsimp only at this; linarith
      have h2 : x.2 - a_last.2 = t * (b.2 - a_last.2) := by
        have := congrArg Prod.snd hxeq; dsimp only at this; linarith
      unfold u sub2; rw [h1, h2]; ring
    let badPts : Finset P2 := X_prev.attach.biUnion (fun x =>
      {(hline_bad x.1 x.2).choose, (hline_bad x.1 x.2).choose_spec.choose})
    -- Since `Γ.pt` is injective on `Ioo (β (Fin.last k) - ε) (β (Fin.last k) + ε)` (width `2ε < π/2 < 2π`),
    -- and `Ioo` is infinite, pick `θ_last ∈ Ioo` with `Γ.pt θ_last ∉ badPts`!
    let I : Set ℝ := Set.Ioo (β (Fin.last k) - ε) (β (Fin.last k) + ε)
    have hI_inj : Set.InjOn Γ.pt I := by
      intro θ₁ h1 θ₂ h2 heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Γ.pt_ne_of_lt_two_pi hlt (by linarith [h1.1, h2.2]) heq
      · exact Γ.pt_ne_of_lt_two_pi hgt (by linarith [h2.1, h1.2]) heq.symm
    have hI_inf : I.Infinite := Set.Ioo_infinite (by linarith)
    have himg_inf : (Γ.pt '' I).Infinite := hI_inf.image hI_inj
    obtain ⟨p_last, ⟨θ_last, hθI, rfl⟩, hnot_bad⟩ := himg_inf.exists_notMem_finset badPts
    have hθ_near : |θ_last - β (Fin.last k)| < ε := abs_lt.mpr ⟨by linarith [hθI.1], by linarith [hθI.2]⟩
    -- Define `β'` by extending `β₀'` with `θ_last` at `Fin.last k`!
    let β' : Fin (k + 1) → ℝ := Fin.snoc β₀' θ_last
    have hβ'_near : ∀ i, |β' i - β i| < ε := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [β', hθ_near]
      · intro j; simp [β', hβ₀_near j, β₀]
    refine ⟨β', hβ'_near,
      fun i j h => hpt_ne_of_sep _ _ (α i) (α j) (by simp [hε0]) (by simp [hε0]) (hsep_aa i j h),
      fun i j h => hpt_ne_of_sep _ _ (β i) (β j) (hβ'_near i) (hβ'_near j) (hsep_bb i j h),
      fun i j => hpt_ne_of_sep _ _ (α i) (β j) (by simp [hε0]) (hβ'_near j) (hsep_ab i j),
      ?_⟩
    intro i₁ i₂ i₃ p hp1 hp2 hp3
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h12, h13, h23⟩
    -- Helper: if two indices are `< k` and the third is `Fin.last k`, contradiction with `hnot_bad`!
    have hcontra : ∀ (j₁ j₂ : Fin k), j₁ ≠ j₂ →
        p ∈ openSeg (Γ.pt (α₀ j₁)) (Γ.pt (β₀' j₁)) →
        p ∈ openSeg (Γ.pt (α₀ j₂)) (Γ.pt (β₀' j₂)) →
        p ∈ openSeg a_last (Γ.pt θ_last) → False := by
      intro j₁ j₂ hj12 h1 h2 hlast
      have hpX : p ∈ X_prev := hX_mem j₁ j₂ hj12 p h1 h2
      have hspec := (hline_bad p hpX).choose_spec.choose_spec (Γ.pt θ_last) (Γ.pt_mem _) hlast
      apply hnot_bad
      refine Finset.mem_biUnion.mpr ⟨⟨p, hpX⟩, Finset.mem_attach _ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hspec
    have hfin_split : ∀ i : Fin (k + 1), i = Fin.last k ∨ ∃ j : Fin k, i = j.castSucc :=
      fun i => if h : i.1 < k then Or.inr ⟨⟨i.1, h⟩, Fin.ext rfl⟩ else Or.inl (Fin.ext (by simp [Fin.last]; omega))
    rcases hfin_split i₁ with rfl | ⟨j₁, rfl⟩
    · rcases hfin_split i₂ with rfl | ⟨j₂, rfl⟩
      · exact h12 rfl
      · rcases hfin_split i₃ with rfl | ⟨j₃, rfl⟩
        · exact h13 rfl
        · have h23' : j₂ ≠ j₃ := fun h => h23 (congrArg Fin.castSucc h)
          simp only [β', Fin.snoc_last, Fin.snoc_castSucc] at hp1 hp2 hp3
          exact hcontra j₂ j₃ h23' hp2 hp3 hp1
    · rcases hfin_split i₂ with rfl | ⟨j₂, rfl⟩
      · rcases hfin_split i₃ with rfl | ⟨j₃, rfl⟩
        · exact h23 rfl
        · have h13' : j₁ ≠ j₃ := fun h => h13 (congrArg Fin.castSucc h)
          simp only [β', Fin.snoc_last, Fin.snoc_castSucc] at hp1 hp2 hp3
          exact hcontra j₁ j₃ h13' hp1 hp3 hp2
      · rcases hfin_split i₃ with rfl | ⟨j₃, rfl⟩
        · have h12' : j₁ ≠ j₂ := fun h => h12 (congrArg Fin.castSucc h)
          simp only [β', Fin.snoc_last, Fin.snoc_castSucc] at hp1 hp2 hp3
          exact hcontra j₁ j₂ h12' hp1 hp2 hp3
        · simp only [β', Fin.snoc_castSucc] at hp1 hp2 hp3
          rcases hno3₀ j₁ j₂ j₃ p hp1 hp2 hp3 with h | h | h
          · exact h12 (congrArg Fin.castSucc h)
          · exact h13 (congrArg Fin.castSucc h)
          · exact h23 (congrArg Fin.castSucc h)

/-- **Trimmed-Arc Chord Exterior Bound:**
For a circular arc `(C, α, β)` with `0 < β - α < 2π`, trim angle `0 < δ < π/6` satisfying
`4 δ < β - α` and `4 δ < 2π - (β - α)`, and step size `0 < h < π/3` with
`h < 2 * (sin (3δ/2) - sin (δ/2))`, every point `p` on a chord `closedSeg (C.pt θ) (C.pt (θ + h))`
with `α + δ ≤ θ` and `θ + h ≤ β - δ` stays strictly outside `B̄(C.pt α, ρ)` (except when `p = C.pt (α + δ)`)
and strictly outside `B̄(C.pt β, ρ)` (except when `p = C.pt (β - δ)`), where `ρ = 2 R sin (δ/2)`,
and within distance `R * h` of `C.pt θ`. -/
lemma circle2_trimmed_chord_props (C : Circle2) {α β δ h θ : ℝ}
    (hδ0 : 0 < δ) (hδ_lt : δ < Real.pi / 6)
    (_h4a : 4 * δ < β - α) (h4b : 4 * δ < 2 * Real.pi - (β - α))
    (hh0 : 0 < h) (hh_lt : h < Real.pi / 3)
    (hh_sin : h < 2 * (Real.sin (3 * δ / 2) - Real.sin (δ / 2)))
    (hθ1 : α + δ ≤ θ) (hθ2 : θ + h ≤ β - δ)
    {p : P2} (hp : p ∈ closedSeg (C.pt θ) (C.pt (θ + h))) :
    distSq2 p (C.pt θ) ≤ (C.radius * h) ^ 2 ∧
    (p ≠ C.pt (α + δ) → 4 * C.radius ^ 2 * Real.sin (δ / 2) ^ 2 < distSq2 p (C.pt α)) ∧
    (p ≠ C.pt (β - δ) → 4 * C.radius ^ 2 * Real.sin (δ / 2) ^ 2 < distSq2 p (C.pt β)) := by
  have hR : 0 < C.radius := C.radius_pos
  have hsin_d_pos : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_3d_pos : 0 < Real.sin (3 * δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rcases hp with ⟨t, ht0, ht1, rfl⟩
  have hchord_le : distSq2 (C.pt θ) (C.pt (θ + h)) ≤ (C.radius * h) ^ 2 := by
    rw [C.distSq_pt]
    have hsub : θ + h - θ = h := by ring
    rw [hsub]
    have hsin_le : Real.sin (h / 2) ≤ h / 2 := Real.sin_le (by linarith)
    have hsin_nn : 0 ≤ Real.sin (h / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsq : Real.sin (h / 2) ^ 2 ≤ (h / 2) ^ 2 := by nlinarith
    nlinarith [sq_nonneg C.radius]
  have hp_dist : distSq2 ((1 - t) * (C.pt θ).1 + t * (C.pt (θ + h)).1,
                          (1 - t) * (C.pt θ).2 + t * (C.pt (θ + h)).2) (C.pt θ) ≤ (C.radius * h) ^ 2 := by
    have heq : distSq2 ((1 - t) * (C.pt θ).1 + t * (C.pt (θ + h)).1,
                        (1 - t) * (C.pt θ).2 + t * (C.pt (θ + h)).2) (C.pt θ) =
        t ^ 2 * distSq2 (C.pt θ) (C.pt (θ + h)) := by
      unfold distSq2 normSq2 sub2; ring
    rw [heq]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hnn : 0 ≤ distSq2 (C.pt θ) (C.pt (θ + h)) := distSq2_nonneg _ _
    nlinarith
  refine ⟨hp_dist, ?_, ?_⟩
  · -- Distance from `C.pt α`
    intro hne_a
    by_cases hsmall : θ + h < α + Real.pi
    · by_cases ht_eq : t = 0
      · subst ht_eq
        have hp_eq : ((1 - (0 : ℝ)) * (C.pt θ).1 + 0 * (C.pt (θ + h)).1,
                      (1 - (0 : ℝ)) * (C.pt θ).2 + 0 * (C.pt (θ + h)).2) = C.pt θ := by ext <;> ring
        rw [hp_eq] at hne_a ⊢
        have hθ_gt : α + δ < θ := lt_of_le_of_ne hθ1 (fun h => hne_a (congrArg C.pt h.symm))
        rw [C.distSq_pt]
        have hsin_lt : Real.sin (δ / 2) < Real.sin ((θ - α) / 2) :=
          Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        have hsq : Real.sin (δ / 2) ^ 2 < Real.sin ((θ - α) / 2) ^ 2 := by nlinarith
        have hsub : α - θ = -(θ - α) := by ring
        rw [hsub, neg_div, Real.sin_neg, neg_sq]
        nlinarith [sq_pos_of_pos hR]
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        have hgt := circle2_chord_distSq_gt C α (θ - α) h (by linarith) hh0 (by linarith) ht_pos
        have heq1 : α + (θ - α) = θ := by ring
        rw [heq1] at hgt
        have hge : 4 * C.radius ^ 2 * Real.sin (δ / 2) ^ 2 ≤ distSq2 (C.pt θ) (C.pt α) := by
          rw [C.distSq_pt]
          have hsub : α - θ = -(θ - α) := by ring
          rw [hsub, neg_div, Real.sin_neg, neg_sq]
          have hsin_le : Real.sin (δ / 2) ≤ Real.sin ((θ - α) / 2) :=
            Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
          have hsq : Real.sin (δ / 2) ^ 2 ≤ Real.sin ((θ - α) / 2) ^ 2 := by nlinarith
          nlinarith [sq_pos_of_pos hR]
        linarith
    · -- `α + π ≤ θ + h`, so `θ - α ≥ 2π/3` and `θ - α ≤ 2π - 5δ`, hence `dist(C.pt θ, C.pt α) ≥ 2 R sin(3δ/2)`!
      push Not at hsmall
      have hsin_ge : Real.sin (3 * δ / 2) ≤ Real.sin ((θ - α) / 2) := by
        by_cases hle_half : (θ - α) / 2 ≤ Real.pi / 2
        · exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hle_half⟩ (by linarith)
        · push Not at hle_half
          rw [← Real.sin_pi_sub ((θ - α) / 2)]
          exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hd_th : 2 * C.radius * Real.sin (3 * δ / 2) ≤ Real.sqrt (distSq2 (C.pt θ) (C.pt α)) := by
        rw [Real.le_sqrt (by positivity) (distSq2_nonneg _ _), C.distSq_pt]
        have hsub : α - θ = -(θ - α) := by ring
        rw [hsub, neg_div, Real.sin_neg, neg_sq]
        have hsq : Real.sin (3 * δ / 2) ^ 2 ≤ Real.sin ((θ - α) / 2) ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos hR]
      set p' : P2 := ((1 - t) * (C.pt θ).1 + t * (C.pt (θ + h)).1,
                      (1 - t) * (C.pt θ).2 + t * (C.pt (θ + h)).2)
      have htri := sqrt_distSq2_triangle (C.pt θ) p' (C.pt α)
      have hsym : distSq2 (C.pt θ) p' = distSq2 p' (C.pt θ) := by unfold distSq2 normSq2 sub2; ring
      have hdp : Real.sqrt (distSq2 (C.pt θ) p') ≤ C.radius * h := by
        rw [hsym]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hp_dist⟩
      have hgt_r : 2 * C.radius * Real.sin (δ / 2) < Real.sqrt (distSq2 p' (C.pt α)) := by
        have hrh : C.radius * h < 2 * C.radius * (Real.sin (3 * δ / 2) - Real.sin (δ / 2)) := by
          have := mul_lt_mul_of_pos_left hh_sin hR; linarith
        linarith
      have hsq := mul_self_lt_mul_self (by positivity) hgt_r
      rw [Real.mul_self_sqrt (distSq2_nonneg _ _)] at hsq
      nlinarith
  · -- Distance from `C.pt β` (symmetric via `circle2_chord_distSq_gt_left`)
    intro hne_b
    by_cases hsmall : β - Real.pi < θ
    · by_cases ht_eq : t = 1
      · subst ht_eq
        have hp_eq : ((1 - (1 : ℝ)) * (C.pt θ).1 + 1 * (C.pt (θ + h)).1,
                      (1 - (1 : ℝ)) * (C.pt θ).2 + 1 * (C.pt (θ + h)).2) = C.pt (θ + h) := by ext <;> ring
        rw [hp_eq] at hne_b ⊢
        have hθ_lt : θ + h < β - δ := lt_of_le_of_ne hθ2 (fun h => hne_b (congrArg C.pt h))
        rw [C.distSq_pt]
        have hsin_lt : Real.sin (δ / 2) < Real.sin ((β - (θ + h)) / 2) :=
          Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        have hsq : Real.sin (δ / 2) ^ 2 < Real.sin ((β - (θ + h)) / 2) ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos hR]
      · have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 ht_eq
        have hgt := circle2_chord_distSq_gt_left C β (β - (θ + h)) h (by linarith) hh0 (by linarith) (sub_pos.mpr ht_lt1)
        have heq1 : β - (β - (θ + h)) = θ + h := by ring
        have heq2 : β - (β - (θ + h)) - h = θ := by ring
        rw [heq2, heq1] at hgt
        have hpt_eq : ((1 - (1 - t)) * (C.pt (θ + h)).1 + (1 - t) * (C.pt θ).1,
                       (1 - (1 - t)) * (C.pt (θ + h)).2 + (1 - t) * (C.pt θ).2) =
                      ((1 - t) * (C.pt θ).1 + t * (C.pt (θ + h)).1,
                       (1 - t) * (C.pt θ).2 + t * (C.pt (θ + h)).2) := by ext <;> ring
        rw [hpt_eq] at hgt
        have hge : 4 * C.radius ^ 2 * Real.sin (δ / 2) ^ 2 ≤ distSq2 (C.pt (θ + h)) (C.pt β) := by
          rw [C.distSq_pt]
          have hsin_le : Real.sin (δ / 2) ≤ Real.sin ((β - (θ + h)) / 2) :=
            Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
          have hsq : Real.sin (δ / 2) ^ 2 ≤ Real.sin ((β - (θ + h)) / 2) ^ 2 := by nlinarith
          nlinarith [sq_pos_of_pos hR]
        linarith
    · push Not at hsmall
      have hsin_ge : Real.sin (3 * δ / 2) ≤ Real.sin ((β - θ) / 2) := by
        by_cases hle_half : (β - θ) / 2 ≤ Real.pi / 2
        · exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hle_half⟩ (by linarith)
        · push Not at hle_half
          rw [← Real.sin_pi_sub ((β - θ) / 2)]
          exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hd_th : 2 * C.radius * Real.sin (3 * δ / 2) ≤ Real.sqrt (distSq2 (C.pt θ) (C.pt β)) := by
        rw [Real.le_sqrt (by positivity) (distSq2_nonneg _ _), C.distSq_pt]
        have hsq : Real.sin (3 * δ / 2) ^ 2 ≤ Real.sin ((β - θ) / 2) ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos hR]
      set p' : P2 := ((1 - t) * (C.pt θ).1 + t * (C.pt (θ + h)).1,
                      (1 - t) * (C.pt θ).2 + t * (C.pt (θ + h)).2)
      have htri := sqrt_distSq2_triangle (C.pt θ) p' (C.pt β)
      have hsym : distSq2 (C.pt θ) p' = distSq2 p' (C.pt θ) := by unfold distSq2 normSq2 sub2; ring
      have hdp : Real.sqrt (distSq2 (C.pt θ) p') ≤ C.radius * h := by
        rw [hsym]; exact Real.sqrt_le_iff.mpr ⟨by positivity, hp_dist⟩
      have hgt_r : 2 * C.radius * Real.sin (δ / 2) < Real.sqrt (distSq2 p' (C.pt β)) := by
        have hrh : C.radius * h < 2 * C.radius * (Real.sin (3 * δ / 2) - Real.sin (δ / 2)) := by
          have := mul_lt_mul_of_pos_left hh_sin hR; linarith
        linarith
      have hsq := mul_self_lt_mul_self (by positivity) hgt_r
      rw [Real.mul_self_sqrt (distSq2_nonneg _ _)] at hsq
      linarith [show (2 * C.radius * Real.sin (δ / 2)) * (2 * C.radius * Real.sin (δ / 2)) =
        4 * C.radius ^ 2 * Real.sin (δ / 2) ^ 2 by ring]

lemma Circle2.continuous_pt (C : Circle2) : Continuous C.pt := by
  unfold Circle2.pt
  exact Continuous.prodMk
    (continuous_const.add (continuous_const.mul Real.continuous_cos))
    (continuous_const.add (continuous_const.mul Real.continuous_sin))

lemma closedArc_distSq_pos_of_notMem (C : Circle2) {a b : ℝ} (hab : a ≤ b) {w : P2}
    (hw : w ∉ closedArc C a b) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ closedArc C a b, d ≤ distSq2 p w := by
  have hcomp : IsCompact (Set.Icc a b) := isCompact_Icc
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  have hcont : Continuous (fun θ : ℝ => distSq2 (C.pt θ) w) := by
    have h1 := C.continuous_pt
    have hx : Continuous (fun θ : ℝ => (C.pt θ).1) :=
      (continuous_fst : Continuous (Prod.fst : P2 → ℝ)).comp h1
    have hy : Continuous (fun θ : ℝ => (C.pt θ).2) :=
      (continuous_snd : Continuous (Prod.snd : P2 → ℝ)).comp h1
    exact ((hx.sub continuous_const).pow 2).add ((hy.sub continuous_const).pow 2)
  obtain ⟨θ₀, hθ₀, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hpos : 0 < distSq2 (C.pt θ₀) w :=
    distSq2_pos (fun heq => hw ⟨θ₀, hθ₀.1, hθ₀.2, heq.symm⟩)
  refine ⟨distSq2 (C.pt θ₀) w, hpos, ?_⟩
  rintro p ⟨θ, h1, h2, rfl⟩
  exact hmin ⟨h1, h2⟩

lemma closedArc_disjoint_distSq_pos (C₁ C₂ : Circle2) {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    (hdisj : Disjoint (closedArc C₁ a₁ b₁) (closedArc C₂ a₂ b₂)) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ closedArc C₁ a₁ b₁, ∀ q ∈ closedArc C₂ a₂ b₂, d ≤ distSq2 p q := by
  have hcomp : IsCompact (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂).Nonempty := ⟨(a₁, a₂), ⟨le_rfl, h1⟩, ⟨le_rfl, h2⟩⟩
  have hcont : Continuous (fun θ : ℝ × ℝ => distSq2 (C₁.pt θ.1) (C₂.pt θ.2)) := by
    have hc1x : Continuous (fun θ : ℝ × ℝ => (C₁.pt θ.1).1) :=
      (continuous_fst : Continuous (Prod.fst : P2 → ℝ)).comp (C₁.continuous_pt.comp continuous_fst)
    have hc1y : Continuous (fun θ : ℝ × ℝ => (C₁.pt θ.1).2) :=
      (continuous_snd : Continuous (Prod.snd : P2 → ℝ)).comp (C₁.continuous_pt.comp continuous_fst)
    have hc2x : Continuous (fun θ : ℝ × ℝ => (C₂.pt θ.2).1) :=
      (continuous_fst : Continuous (Prod.fst : P2 → ℝ)).comp (C₂.continuous_pt.comp continuous_snd)
    have hc2y : Continuous (fun θ : ℝ × ℝ => (C₂.pt θ.2).2) :=
      (continuous_snd : Continuous (Prod.snd : P2 → ℝ)).comp (C₂.continuous_pt.comp continuous_snd)
    exact ((hc1x.sub hc2x).pow 2).add ((hc1y.sub hc2y).pow 2)
  obtain ⟨⟨t₁, t₂⟩, ht, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hpos : 0 < distSq2 (C₁.pt t₁) (C₂.pt t₂) := by
    refine distSq2_pos (fun heq => ?_)
    exact Set.disjoint_left.mp hdisj ⟨t₁, ht.1.1, ht.1.2, rfl⟩ ⟨t₂, ht.2.1, ht.2.2, heq⟩
  refine ⟨distSq2 (C₁.pt t₁) (C₂.pt t₂), hpos, ?_⟩
  rintro p ⟨θ₁, ha1, hb1, rfl⟩ q ⟨θ₂, ha2, hb2, rfl⟩
  exact @hmin (θ₁, θ₂) ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩

/-! ## Section 2: Arc Splitting, Angle Separation, and Intersection Counting -/

open Classical in
/-- Canonical angle `θ ∈ (a, b)` for `p ∈ openArc C a b` (and `a` otherwise). -/
noncomputable def arcAngle (C : Circle2) (a b : ℝ) (p : P2) : ℝ :=
  if h : p ∈ openArc C a b then h.choose else a

lemma arcAngle_spec (C : Circle2) {a b : ℝ} {p : P2} (hp : p ∈ openArc C a b) :
    a < arcAngle C a b p ∧ arcAngle C a b p < b ∧ C.pt (arcAngle C a b p) = p := by
  simp only [arcAngle, dite_eq_left_of_eq_true (eq_true hp)]
  exact ⟨hp.choose_spec.1, hp.choose_spec.2.1, hp.choose_spec.2.2.symm⟩

lemma arcAngle_eq_of_pt (C : Circle2) {a b θ : ℝ} (hspan : b - a < 2 * Real.pi)
    (h1 : a < θ) (h2 : θ < b) : arcAngle C a b (C.pt θ) = θ := by
  have hp : C.pt θ ∈ openArc C a b := ⟨θ, h1, h2, rfl⟩
  obtain ⟨ha, hb, hpt⟩ := arcAngle_spec C hp
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact C.pt_ne_of_lt_two_pi hlt (by linarith) hpt
  · exact C.pt_ne_of_lt_two_pi hgt (by linarith) hpt.symm

open Classical in
/-- Sorted list of interior splitting angles from `I_pts ∩ openArc C a b`. -/
noncomputable def splitMidAngles (I_pts : Finset P2) (C : Circle2) (a b : ℝ) : List ℝ :=
  ((I_pts.filter (fun p => p ∈ openArc C a b)).image (arcAngle C a b)).sort (· ≤ ·)

open Classical in
/-- Full strictly increasing list of splitting angles `[a, θ₁, ..., θ_{m-1}, b]`. -/
noncomputable def splitAngles (I_pts : Finset P2) (C : Circle2) (a b : ℝ) : List ℝ :=
  a :: splitMidAngles I_pts C a b ++ [b]

lemma splitAngles_len (I_pts : Finset P2) (C : Circle2) (a b : ℝ) :
    2 ≤ (splitAngles I_pts C a b).length := by
  simp [splitAngles]

lemma splitAngles_head (I_pts : Finset P2) (C : Circle2) (a b : ℝ) :
    (splitAngles I_pts C a b)[0]'(by have := splitAngles_len I_pts C a b; omega) = a := by
  simp [splitAngles]

lemma splitAngles_last (I_pts : Finset P2) (C : Circle2) (a b : ℝ) :
    (splitAngles I_pts C a b)[(splitAngles I_pts C a b).length - 1]'(by
      have := splitAngles_len I_pts C a b; omega) = b := by
  have h1 : (splitAngles I_pts C a b).length - 1 = (splitMidAngles I_pts C a b).length + 1 := by
    simp [splitAngles]
  have h2 : (splitAngles I_pts C a b)[(splitAngles I_pts C a b).length - 1]'(by
      have := splitAngles_len I_pts C a b; omega) =
      (a :: (splitMidAngles I_pts C a b ++ [b]))[(splitMidAngles I_pts C a b).length + 1]'(by simp) := by
    unfold splitAngles; congr 1
  rw [h2, List.getElem_cons_succ, List.getElem_append_right (le_refl _)]
  simp

lemma splitAngles_mem_mid (I_pts : Finset P2) (C : Circle2) {a b : ℝ}
    {r : ℕ} (hr1 : 0 < r) (hr2 : r + 1 < (splitAngles I_pts C a b).length) :
    let θ := (splitAngles I_pts C a b)[r]'(by omega)
    a < θ ∧ θ < b ∧ C.pt θ ∈ I_pts ∧ C.pt θ ∈ openArc C a b := by
  classical
  have hlen : (splitAngles I_pts C a b).length = (splitMidAngles I_pts C a b).length + 2 := by
    simp [splitAngles]
  have hget : (splitAngles I_pts C a b)[r]'(by omega) = (splitMidAngles I_pts C a b)[r - 1]'(by omega) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
    simp only [splitAngles, List.cons_append, List.getElem_cons_succ, Nat.succ_sub_one]
    rw [List.getElem_append_left (by omega)]
  dsimp only
  rw [hget]
  have hmem : (splitMidAngles I_pts C a b)[r - 1]'(by omega) ∈ splitMidAngles I_pts C a b :=
    List.getElem_mem _
  unfold splitMidAngles at hmem
  rw [Finset.mem_sort] at hmem
  rcases Finset.mem_image.mp hmem with ⟨p, hp, heq⟩
  rcases Finset.mem_filter.mp hp with ⟨hpI, hpo⟩
  obtain ⟨h1, h2, hpt⟩ := arcAngle_spec C hpo
  change a < _ ∧ _ < b ∧ C.pt _ ∈ I_pts ∧ C.pt _ ∈ openArc C a b
  unfold splitMidAngles
  rw [← heq, hpt]
  exact ⟨h1, h2, hpI, hpo⟩

lemma splitAngles_strict (I_pts : Finset P2) (C : Circle2) {a b : ℝ} (hab : a < b)
    {r : ℕ} (hr : r + 1 < (splitAngles I_pts C a b).length) :
    (splitAngles I_pts C a b)[r]'(by omega) < (splitAngles I_pts C a b)[r + 1]'hr := by
  have hlen : (splitAngles I_pts C a b).length = (splitMidAngles I_pts C a b).length + 2 := by
    simp [splitAngles]
  by_cases hr0 : r = 0
  · subst hr0
    rw [splitAngles_head]
    by_cases h1 : 1 + 1 < (splitAngles I_pts C a b).length
    · exact (splitAngles_mem_mid I_pts C (by omega) h1).1
    · have heq : (splitAngles I_pts C a b)[1]'hr =
          (splitAngles I_pts C a b)[(splitAngles I_pts C a b).length - 1]'(by omega) := by
        congr 1; omega
      rw [heq, splitAngles_last]; exact hab
  · by_cases hlast : r + 1 + 1 = (splitAngles I_pts C a b).length
    · have hm := splitAngles_mem_mid I_pts C (by omega : 0 < r) (by omega)
      have heq : (splitAngles I_pts C a b)[r + 1]'hr =
          (splitAngles I_pts C a b)[(splitAngles I_pts C a b).length - 1]'(by omega) := by
        congr 1; omega
      rw [heq, splitAngles_last]; exact hm.2.1
    · have h1 : (splitAngles I_pts C a b)[r]'(by omega) = (splitMidAngles I_pts C a b)[r - 1]'(by omega) := by
        rcases Nat.exists_eq_succ_of_ne_zero hr0 with ⟨k, rfl⟩
        simp only [splitAngles, List.cons_append, List.getElem_cons_succ, Nat.succ_sub_one]
        rw [List.getElem_append_left (by omega)]
      have h2 : (splitAngles I_pts C a b)[r + 1]'hr = (splitMidAngles I_pts C a b)[r]'(by omega) := by
        simp only [splitAngles, List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by omega)]
      rw [h1, h2]
      have hpw : (splitMidAngles I_pts C a b).Pairwise (· ≤ ·) := Finset.pairwise_sort _ (· ≤ ·)
      have hnd : (splitMidAngles I_pts C a b).Nodup := Finset.sort_nodup _ (· ≤ ·)
      have hle : (splitMidAngles I_pts C a b)[r - 1]'(by omega) ≤ (splitMidAngles I_pts C a b)[r]'(by omega) :=
        List.pairwise_iff_getElem.mp hpw (r - 1) r (by omega) (by omega) (by omega)
      have hne : (splitMidAngles I_pts C a b)[r - 1]'(by omega) ≠ (splitMidAngles I_pts C a b)[r]'(by omega) :=
        List.pairwise_iff_getElem.mp hnd (r - 1) r (by omega) (by omega) (by omega)
      exact lt_of_le_of_ne hle hne

lemma splitAngles_mono (I_pts : Finset P2) (C : Circle2) {a b : ℝ} (hab : a < b)
    {r₁ r₂ : ℕ} (h1 : r₁ < (splitAngles I_pts C a b).length)
    (h2 : r₂ < (splitAngles I_pts C a b).length) (hlt : r₁ < r₂) :
    (splitAngles I_pts C a b)[r₁]'h1 < (splitAngles I_pts C a b)[r₂]'h2 := by
  induction hlt with
  | refl => exact splitAngles_strict I_pts C hab h2
  | @step m hlt' ih => exact lt_trans (ih (by omega)) (splitAngles_strict I_pts C hab h2)

lemma splitAngles_no_I (I_pts : Finset P2) (C : Circle2) {a b : ℝ} (hab : a < b)
    (hspan : b - a < 2 * Real.pi)
    {r : ℕ} (hr : r + 1 < (splitAngles I_pts C a b).length)
    {w : P2} (hw : w ∈ I_pts) :
    w ∉ openArc C ((splitAngles I_pts C a b)[r]'(by omega)) ((splitAngles I_pts C a b)[r + 1]'hr) := by
  classical
  rintro ⟨θ, hθ1, hθ2, rfl⟩
  have ha_le : a ≤ (splitAngles I_pts C a b)[r]'(by omega) := by
    by_cases hr0 : r = 0
    · subst hr0; rw [splitAngles_head]
    · exact le_of_lt (splitAngles_mem_mid I_pts C (by omega) hr).1
  have hb_ge : (splitAngles I_pts C a b)[r + 1]'hr ≤ b := by
    by_cases hlast : r + 1 + 1 = (splitAngles I_pts C a b).length
    · have heq : (splitAngles I_pts C a b)[r + 1]'hr =
          (splitAngles I_pts C a b)[(splitAngles I_pts C a b).length - 1]'(by omega) := by
        congr 1; omega
      rw [heq, splitAngles_last]
    · exact le_of_lt (splitAngles_mem_mid I_pts C (by omega) (by omega)).2.1
  have hmem_o : C.pt θ ∈ openArc C a b := ⟨θ, by linarith, by linarith, rfl⟩
  have hmem_mid : θ ∈ splitMidAngles I_pts C a b := by
    unfold splitMidAngles
    rw [Finset.mem_sort]
    refine Finset.mem_image.mpr ⟨C.pt θ, Finset.mem_filter.mpr ⟨hw, hmem_o⟩, ?_⟩
    exact arcAngle_eq_of_pt C hspan (by linarith) (by linarith)
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem_mid
  have hlen : (splitAngles I_pts C a b).length = (splitMidAngles I_pts C a b).length + 2 := by
    simp [splitAngles]
  have hget' : (splitAngles I_pts C a b)[k + 1]'(by omega) = θ := by
    simp only [splitAngles, List.cons_append, List.getElem_cons_succ]
    rw [List.getElem_append_left hk]; exact hget
  rcases lt_or_ge (k + 1) (r + 1) with hlt | hge
  · have hle_r : k + 1 ≤ r := by omega
    rcases eq_or_lt_of_le hle_r with heq | hlt'
    · have h1 : (splitAngles I_pts C a b)[r]'(by omega) = θ := by
        rw [← hget']; congr 1; omega
      linarith
    · have := splitAngles_mono I_pts C hab (by omega) (by omega) hlt'
      rw [hget'] at this; linarith
  · rcases eq_or_lt_of_le hge with heq | hgt
    · have h1 : (splitAngles I_pts C a b)[r + 1]'hr = θ := by
        rw [← hget']; congr 1
      linarith
    · have := splitAngles_mono I_pts C hab hr (by omega) hgt
      rw [hget'] at this; linarith

lemma splitAngles_mem_of_I (I_pts : Finset P2) (C : Circle2) {a b : ℝ}
    (hspan : b - a < 2 * Real.pi) {w : P2} (hwI : w ∈ I_pts) (hwo : w ∈ openArc C a b) :
    ∃ r, 0 < r ∧ ∃ hr : r + 1 < (splitAngles I_pts C a b).length,
      C.pt ((splitAngles I_pts C a b)[r]'(by omega)) = w := by
  classical
  obtain ⟨θ, h1, h2, rfl⟩ := hwo
  have hmem_mid : θ ∈ splitMidAngles I_pts C a b := by
    unfold splitMidAngles
    rw [Finset.mem_sort]
    exact Finset.mem_image.mpr ⟨C.pt θ, Finset.mem_filter.mpr ⟨hwI, ⟨θ, h1, h2, rfl⟩⟩,
      arcAngle_eq_of_pt C hspan h1 h2⟩
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem_mid
  have hlen : (splitAngles I_pts C a b).length = (splitMidAngles I_pts C a b).length + 2 := by
    simp [splitAngles]
  refine ⟨k + 1, by omega, by omega, ?_⟩
  have hget' : (splitAngles I_pts C a b)[k + 1]'(by omega) = θ := by
    simp only [splitAngles, List.cons_append, List.getElem_cons_succ]
    rw [List.getElem_append_left hk]; exact hget
  rw [hget']

/-- Given a finite set `S` of points on `∂B(w, ρ)` (`ρ > 0`), there exist angles `φ : P2 → ℝ` and
a positive separation `ε ∈ (0, π / 6]` such that `annPt w ρ (φ p) = p` for all `p ∈ S` and
`cos (φ p - φ q) ≤ cos (2 ε)` for all distinct `p, q ∈ S`. -/
lemma exists_angle_sep_on_circle (w : P2) {ρ : ℝ} (hρ : 0 < ρ) (S : Finset P2)
    (hS : ∀ p ∈ S, distSq2 p w = ρ ^ 2) :
    ∃ (φ : P2 → ℝ) (ε : ℝ),
      0 < ε ∧ ε ≤ Real.pi / 6 ∧
      (∀ p ∈ S, annPt w ρ (φ p) = p) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Real.cos (φ p - φ q) ≤ Real.cos (2 * ε)) := by
  classical
  let Cw : Circle2 := ⟨w, ρ, hρ⟩
  let φ : P2 → ℝ := fun p => if h : Cw.mem p then (Cw.exists_angle h).choose else 0
  have hφ : ∀ p ∈ S, annPt w ρ (φ p) = p := by
    intro p hp
    have hm : Cw.mem p := hS p hp
    have hsp := (Cw.exists_angle hm).choose_spec.2.2
    change Cw.pt (φ p) = p
    simp only [φ, dite_eq_left_of_eq_true (eq_true hm)]; exact hsp
  let pairs : Finset (P2 × P2) := (S ×ˢ S).filter (fun pq => pq.1 ≠ pq.2)
  have hcos_lt : ∀ pq ∈ pairs, Real.cos (φ pq.1 - φ pq.2) < 1 := by
    intro pq hpq
    rcases Finset.mem_filter.mp hpq with ⟨hprod, hne⟩
    rcases Finset.mem_product.mp hprod with ⟨hp, hq⟩
    have hd_pos : 0 < distSq2 pq.1 pq.2 := distSq2_pos hne
    have hd_eq : distSq2 pq.1 pq.2 = 2 * ρ ^ 2 * (1 - Real.cos (φ pq.1 - φ pq.2)) := by
      conv_lhs => rw [← hφ pq.1 hp, ← hφ pq.2 hq]
      unfold annPt distSq2 normSq2 sub2
      have h1 := Real.cos_sq_add_sin_sq (φ pq.1)
      have h2 := Real.cos_sq_add_sin_sq (φ pq.2)
      rw [Real.cos_sub]
      linear_combination ρ ^ 2 * h1 + ρ ^ 2 * h2
    have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
    nlinarith
  let M : ℝ := if hne : pairs.Nonempty then
      max (1 / 2) ((pairs.image (fun pq => Real.cos (φ pq.1 - φ pq.2))).max' (hne.image _))
    else 1 / 2
  have hM_ge : (1 : ℝ) / 2 ≤ M := by
    dsimp [M]; split_ifs; exact le_max_left _ _; exact le_rfl
  have hM_lt : M < 1 := by
    dsimp [M]; split_ifs with hne
    · refine max_lt (by norm_num) ?_
      rw [Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨pq, hpq, rfl⟩
      exact hcos_lt pq hpq
    · norm_num
  have hM_bound : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Real.cos (φ p - φ q) ≤ M := by
    intro p hp q hq hne
    have hmem : (p, q) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩
    have hneP : pairs.Nonempty := ⟨(p, q), hmem⟩
    have hle_max : Real.cos (φ p - φ q) ≤ (pairs.image (fun pq => Real.cos (φ pq.1 - φ pq.2))).max' (hneP.image _) :=
      Finset.le_max' (pairs.image (fun pq => Real.cos (φ pq.1 - φ pq.2))) (Real.cos (φ p - φ q))
        (Finset.mem_image.mpr ⟨(p, q), hmem, rfl⟩)
    have hMeq : M = max (1 / 2) ((pairs.image (fun pq => Real.cos (φ pq.1 - φ pq.2))).max' (hneP.image _)) := by
      simp only [M, dite_eq_left_of_eq_true (eq_true hneP)]
    rw [hMeq]
    exact le_trans hle_max (le_max_right _ _)
  let ε : ℝ := Real.arccos M / 2
  have hε0 : 0 < ε := by
    dsimp [ε]
    have hpos : 0 < Real.arccos M := by
      rw [← Real.arccos_one]
      exact Real.arccos_lt_arccos (by linarith) hM_lt le_rfl
    linarith
  have hε_le : ε ≤ Real.pi / 6 := by
    dsimp [ε]
    have hle : Real.arccos M ≤ Real.pi / 3 := by
      rw [show Real.pi / 3 = Real.arccos (1 / 2) by
        rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]]
      exact Real.arccos_le_arccos hM_ge
    linarith
  have hcos_2ε : Real.cos (2 * ε) = M := by
    have : 2 * ε = Real.arccos M := by dsimp [ε]; ring
    rw [this, Real.cos_arccos (by linarith) (le_of_lt hM_lt)]
  refine ⟨φ, ε, hε0, hε_le, hφ, fun p hp q hq hne => by rw [hcos_2ε]; exact hM_bound p hp q hq hne⟩

open Classical in
/-- Counting lemma: the sum over all points `w ∈ I_pts` of `(number of circles of 𝒞 through w).choose 2`
is at most `𝒞.card ^ 2` (since any two distinct circles intersect in at most 2 points). -/
lemma sum_choose_two_circle_inter (𝒞 : Finset Circle2) (I_pts : Finset P2) :
    ∑ w ∈ I_pts, (𝒞.filter (fun C => C.mem w)).card.choose 2 ≤ 𝒞.card ^ 2 := by
  classical
  have hstep1 : ∑ w ∈ I_pts, (𝒞.filter (fun C => C.mem w)).card.choose 2 =
      ∑ S ∈ 𝒞.powersetCard 2, (I_pts.filter (fun w => ∀ C ∈ S, C.mem w)).card := by
    calc ∑ w ∈ I_pts, (𝒞.filter (fun C => C.mem w)).card.choose 2
        = ∑ w ∈ I_pts, ((𝒞.filter (fun C => C.mem w)).powersetCard 2).card := by
            refine Finset.sum_congr rfl (fun w _ => (Finset.card_powersetCard 2 _).symm)
      _ = ∑ w ∈ I_pts, ∑ S ∈ 𝒞.powersetCard 2, if ∀ C ∈ S, C.mem w then 1 else 0 := by
            refine Finset.sum_congr rfl (fun w _ => ?_)
            rw [← Finset.card_filter]
            congr 1; ext S
            simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
            constructor
            · rintro ⟨hsub, hcard⟩
              exact ⟨⟨fun C hC => (hsub hC).1, hcard⟩, fun C hC => (hsub hC).2⟩
            · rintro ⟨⟨hsub, hcard⟩, hmem⟩
              exact ⟨fun C hC => ⟨hsub hC, hmem C hC⟩, hcard⟩
      _ = ∑ S ∈ 𝒞.powersetCard 2, ∑ w ∈ I_pts, if ∀ C ∈ S, C.mem w then 1 else 0 := Finset.sum_comm
      _ = ∑ S ∈ 𝒞.powersetCard 2, (I_pts.filter (fun w => ∀ C ∈ S, C.mem w)).card := by
            refine Finset.sum_congr rfl (fun S _ => by rw [Finset.card_filter])
  rw [hstep1]
  have hle2 : ∀ S ∈ 𝒞.powersetCard 2, (I_pts.filter (fun w => ∀ C ∈ S, C.mem w)).card ≤ 2 := by
    intro S hS
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨C₁, C₂, hne, rfl⟩
    obtain ⟨p₁, p₂, hp⟩ := circle2_inter_le_two C₁ C₂ hne
    have hsub : I_pts.filter (fun w => ∀ C ∈ ({C₁, C₂} : Finset Circle2), C.mem w) ⊆ {p₁, p₂} := by
      intro w hw
      have hall := (Finset.mem_filter.mp hw).2
      rcases hp w (hall C₁ (by simp)) (hall C₂ (by simp)) with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hsum_le : ∑ S ∈ 𝒞.powersetCard 2, (I_pts.filter (fun w => ∀ C ∈ S, C.mem w)).card ≤
      ∑ _S ∈ 𝒞.powersetCard 2, 2 := Finset.sum_le_sum hle2
  rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard] at hsum_le
  have hch : 𝒞.card.choose 2 * 2 ≤ 𝒞.card ^ 2 := by
    rw [Nat.choose_two_right]
    have h1 := Nat.div_mul_le_self (𝒞.card * (𝒞.card - 1)) 2
    nlinarith [Nat.sub_le 𝒞.card 1]
  omega

/-! ## Section 3: Circular-Arc Simple Crossing Lemma -/

/-- Exact trim angle `δ = 2 arcsin (ρ / (2 R))` so that `distSq2 (C.pt (θ ± δ)) (C.pt θ) = ρ²`. -/
noncomputable def trimDelta (C : Circle2) (ρ : ℝ) : ℝ :=
  2 * Real.arcsin (ρ / (2 * C.radius))

lemma trimDelta_props (C : Circle2) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < C.radius) :
    0 < trimDelta C ρ ∧ trimDelta C ρ < Real.pi / 3 ∧
    Real.sin (trimDelta C ρ / 2) = ρ / (2 * C.radius) ∧
    (∀ θ : ℝ, distSq2 (C.pt (θ + trimDelta C ρ)) (C.pt θ) = ρ ^ 2) ∧
    (∀ θ : ℝ, distSq2 (C.pt (θ - trimDelta C ρ)) (C.pt θ) = ρ ^ 2) := by
  have hR : 0 < C.radius := C.radius_pos
  have hq0 : 0 < ρ / (2 * C.radius) := div_pos hρ (by linarith)
  have hq_lt : ρ / (2 * C.radius) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have harc_pos : 0 < Real.arcsin (ρ / (2 * C.radius)) := Real.arcsin_pos.mpr hq0
  have harc_lt : Real.arcsin (ρ / (2 * C.radius)) < Real.pi / 6 := by
    rw [show Real.pi / 6 = Real.arcsin (1 / 2) by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]]
    exact Real.arcsin_lt_arcsin (by linarith) hq_lt (by norm_num)
  have hsin : Real.sin (trimDelta C ρ / 2) = ρ / (2 * C.radius) := by
    unfold trimDelta
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.sin_arcsin (by linarith) (by linarith)]
  refine ⟨by unfold trimDelta; linarith, by unfold trimDelta; linarith, hsin, ?_, ?_⟩
  · intro θ
    rw [C.distSq_pt]
    have hsub : θ - (θ + trimDelta C ρ) = -trimDelta C ρ := by ring
    rw [hsub, neg_div, Real.sin_neg, neg_sq, hsin]
    field_simp [ne_of_gt hR]; ring
  · intro θ
    rw [C.distSq_pt]
    have hsub : θ - (θ - trimDelta C ρ) = trimDelta C ρ := by ring
    rw [hsub, hsin]
    field_simp [ne_of_gt hR]; ring

lemma trimDelta_lt_of_bound (C : Circle2) {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 < B)
    (hρ_le : ρ < 2 * C.radius * Real.sin (min (Real.pi / 12) (B / 2))) :
    trimDelta C ρ < min (Real.pi / 6) B := by
  have hR : 0 < C.radius := C.radius_pos
  set m := min (Real.pi / 12) (B / 2)
  have hm0 : 0 < m := lt_min (by positivity) (by linarith)
  have hm_le : m ≤ Real.pi / 12 := min_le_left _ _
  have hq_lt : ρ / (2 * C.radius) < Real.sin m := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have harc_lt : Real.arcsin (ρ / (2 * C.radius)) < m := by
    have hm_arc : m = Real.arcsin (Real.sin m) :=
      (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).symm
    rw [hm_arc]
    exact Real.arcsin_lt_arcsin (by linarith [div_pos hρ (show 0 < 2 * C.radius by linarith)]) hq_lt (Real.sin_le_one m)
  unfold trimDelta
  exact lt_min (by linarith [min_le_left (Real.pi / 12) (B / 2)])
               (by linarith [min_le_right (Real.pi / 12) (B / 2)])

/-- Helper: positive real smaller than every element of a finite set of positive reals. -/
lemma exists_pos_lt_finset {α : Type*} (S : Finset α) (f : α → ℝ) (hf : ∀ x ∈ S, 0 < f x) (B : ℝ) (hB : 0 < B) :
    ∃ r : ℝ, 0 < r ∧ r < B ∧ ∀ x ∈ S, r < f x := by
  classical
  by_cases hne : S.Nonempty
  · let m := (S.image f).min' (hne.image f)
    have hm_pos : 0 < m := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hf x hx
    refine ⟨min B m / 2, by positivity, by linarith [min_le_left B m], fun x hx => ?_⟩
    have hx_ge : m ≤ f x := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    linarith [min_le_right B m]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨B / 2, by linarith, by linarith, fun x hx => absurd hx (Finset.notMem_empty x)⟩

/-- Helper: explicit `N`-chord point along trimmed sub-arc `(C, α + δ, β - δ)`. -/
noncomputable def trimmedPt (C : Circle2) (α β δ : ℝ) (N j : ℕ) : P2 :=
  C.pt (α + δ + (j : ℝ) * ((β - α - 2 * δ) / (N : ℝ)))

/-- Explicit vertex `k` of the stride-`(N + 3)` polygonal chain for an edge with splitting angles `angs`,
trim delta `δ`, subdivision count `N`, and inner-ball points `pin` / `pout` at interior indices `1 ≤ r < m`. -/
noncomputable def arcChainPt (C : Circle2) (angs : List ℝ) (δ : ℝ) (N : ℕ)
    (pin pout : ℕ → P2) (k : ℕ) : P2 :=
  let m := angs.length - 1
  if k = 0 then C.pt (angs.getD 0 0)
  else if k + 1 = m * (N + 3) then C.pt (angs.getD m 0)
  else
    let q := (k - 1) / (N + 3)
    let rem := (k - 1) % (N + 3)
    if rem ≤ N then trimmedPt C (angs.getD q 0) (angs.getD (q + 1) 0) δ N rem
    else if rem = N + 1 then pin (q + 1)
    else pout (q + 1)

noncomputable def arcChain (C : Circle2) (angs : List ℝ) (δ : ℝ) (N : ℕ)
    (pin pout : ℕ → P2) : List P2 :=
  (List.range ((angs.length - 1) * (N + 3))).map (arcChainPt C angs δ N pin pout)

lemma arcChain_length (C : Circle2) (angs : List ℝ) (δ : ℝ) (N : ℕ) (pin pout : ℕ → P2) :
    (arcChain C angs δ N pin pout).length = (angs.length - 1) * (N + 3) := by
  simp [arcChain]

lemma arcChain_getElem (C : Circle2) (angs : List ℝ) (δ : ℝ) (N : ℕ) (pin pout : ℕ → P2)
    (k : ℕ) (hk : k < (arcChain C angs δ N pin pout).length) :
    (arcChain C angs δ N pin pout)[k]'hk = arcChainPt C angs δ N pin pout k := by
  simp [arcChain]


end JSP000528
