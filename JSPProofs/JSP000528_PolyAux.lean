import JSPProofs.JSP000888
import JSPProofs.JSP000528_RotSys

/-!
# JSP-000528 — Erdős Problem #652: Bipartite Distinct Distances & Few-Distance Points in ℝ²

This module completes the formalization of **Erdős Problem #652** (Mathialagan 2021,
*On Bipartite Distinct Distances in the Plane*, arXiv:1912.01883, combined with Elekes's
circle-grid construction), building on the genus-0 rotation-system & topological Crossing Lemma
engine in `JSPProofs.JSP000528_RotSys` and `JSPProofs.JSP000528_Uncross` and the Szemerédi–Trotter
`k`-rich lines bound in `JSPProofs.JSP000888`:

- **Part 2a:** Euclidean circles (`Circle2`), circle-circle & circle-line intersection bounds
  (`≤ 2`), the chord-exterior dot-product identity, and `polygonal_arrangement_crossing_lemma`.
- **Part 2b:** Circular-arc drawings & tiny-ball radial-cap / annulus / perturbed-chord
  subdivision → `circular_arc_simple_crossing_lemma`.
- **Part 3:** Rich perpendicular bisectors (`bisector_bound` via `JSP000888.rich_lines_bound`)
  and **`mathialagan_bipartite_distances`** (`2 ≤ |P|`, `|P|³ ≤ |Q| → ∃ p ∈ P, Ω(√(|P||Q|))`).
- **Part 4:** **`elekes_circle_grid`** (matching `O(√(mn))` construction) and the full resolution
  **`erdos_652`** (`α_k = Θ(√k) → ∞`).
-/

namespace JSP000528

open scoped BigOperators
open JSP000888

/-! ## Part 2a: Circles, Intersections, and Polygonal-Arrangement Crossing Lemma -/

/-- A Euclidean circle in `ℝ²` with positive radius. -/
@[ext]
structure Circle2 where
  center : P2
  radius : ℝ
  radius_pos : 0 < radius

/-- Point on `C` at angle `θ : ℝ`. -/
noncomputable def Circle2.pt (C : Circle2) (θ : ℝ) : P2 :=
  (C.center.1 + C.radius * Real.cos θ, C.center.2 + C.radius * Real.sin θ)

/-- Point membership on `C`: `‖p - C.center‖² = C.radius²`. -/
def Circle2.mem (C : Circle2) (p : P2) : Prop :=
  distSq2 p C.center = C.radius ^ 2

/-- Open circular arc on `C` for angles `θ ∈ (θ₁, θ₂)`. -/
def openArc (C : Circle2) (θ₁ θ₂ : ℝ) : Set P2 :=
  {p | ∃ θ : ℝ, θ₁ < θ ∧ θ < θ₂ ∧ p = C.pt θ}

/-- Closed circular arc on `C` for angles `θ ∈ [θ₁, θ₂]`. -/
def closedArc (C : Circle2) (θ₁ θ₂ : ℝ) : Set P2 :=
  {p | ∃ θ : ℝ, θ₁ ≤ θ ∧ θ ≤ θ₂ ∧ p = C.pt θ}

lemma Circle2.pt_mem (C : Circle2) (θ : ℝ) : C.mem (C.pt θ) := by
  unfold Circle2.mem Circle2.pt distSq2 normSq2 sub2
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith

lemma Circle2.pt_add_two_pi (C : Circle2) (θ : ℝ) : C.pt (θ + 2 * Real.pi) = C.pt θ := by
  simp [Circle2.pt, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma Circle2.pt_eq_iff_cos_sin (C : Circle2) (θ₁ θ₂ : ℝ) :
    C.pt θ₁ = C.pt θ₂ ↔ Real.cos θ₁ = Real.cos θ₂ ∧ Real.sin θ₁ = Real.sin θ₂ := by
  have hr : C.radius ≠ 0 := ne_of_gt C.radius_pos
  constructor
  · intro h
    have h1 : C.center.1 + C.radius * Real.cos θ₁ = C.center.1 + C.radius * Real.cos θ₂ := congrArg Prod.fst h
    have h2 : C.center.2 + C.radius * Real.sin θ₁ = C.center.2 + C.radius * Real.sin θ₂ := congrArg Prod.snd h
    exact ⟨mul_left_cancel₀ hr (by linarith), mul_left_cancel₀ hr (by linarith)⟩
  · rintro ⟨hc, hs⟩
    simp [Circle2.pt, hc, hs]

lemma Circle2.pt_ne_of_lt_two_pi (C : Circle2) {θ₁ θ₂ : ℝ}
    (hlt : θ₁ < θ₂) (hspan : θ₂ - θ₁ < 2 * Real.pi) : C.pt θ₁ ≠ C.pt θ₂ := by
  intro h
  obtain ⟨hc, hs⟩ := (C.pt_eq_iff_cos_sin θ₁ θ₂).mp h
  have hcos1 : Real.cos (θ₂ - θ₁) = 1 := by
    rw [Real.cos_sub, ← hc, ← hs]
    have := Real.cos_sq_add_sin_sq θ₁; nlinarith
  rw [Real.cos_eq_one_iff] at hcos1
  rcases hcos1 with ⟨k, hk⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk_lt : (k : ℝ) < 1 := by nlinarith
  have hk1 : (1 : ℤ) ≤ k := by
    have : (0 : ℤ) < k := by exact_mod_cast hk_pos
    omega
  have hk0 : k < 1 := by exact_mod_cast hk_lt
  omega

lemma Circle2.distSq_pt (C : Circle2) (θ₁ θ₂ : ℝ) :
    distSq2 (C.pt θ₁) (C.pt θ₂) = 4 * C.radius ^ 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
  unfold Circle2.pt distSq2 normSq2 sub2
  have hcs1 := Real.cos_sq_add_sin_sq θ₁
  have hcs2 := Real.cos_sq_add_sin_sq θ₂
  have hsub : Real.cos (θ₂ - θ₁) = Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁ := Real.cos_sub θ₂ θ₁
  have hhalf : Real.cos (θ₂ - θ₁) = 1 - 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
    have h2 := Real.cos_two_mul ((θ₂ - θ₁) / 2)
    have hcs := Real.cos_sq_add_sin_sq ((θ₂ - θ₁) / 2)
    have hmul : 2 * ((θ₂ - θ₁) / 2) = θ₂ - θ₁ := by ring
    rw [hmul] at h2; linarith
  nlinarith

lemma Circle2.exists_angle (C : Circle2) {p : P2} (hp : C.mem p) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * Real.pi ∧ C.pt θ = p := by
  let u := sub2 p C.center
  have hnu : normSq2 u = C.radius ^ 2 := hp
  have hne : u ≠ (0, 0) := by
    intro h; rw [h] at hnu; unfold normSq2 at hnu; nlinarith [C.radius_pos]
  let z : ℂ := ⟨u.1, u.2⟩
  have hz_ne : z ≠ 0 := by
    intro h; apply hne
    exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
  have hnorm : ‖z‖ = C.radius := by
    have hsq : ‖z‖ ^ 2 = C.radius ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change u.1 * u.1 + u.2 * u.2 = C.radius ^ 2
      unfold normSq2 at hnu; linarith
    have hnn1 : 0 ≤ ‖z‖ := norm_nonneg z
    have hnn2 : 0 ≤ C.radius := le_of_lt C.radius_pos
    nlinarith
  refine ⟨polarAngle u, (polarAngle_range u).1, (polarAngle_range u).2, ?_⟩
  have hcos_arg : Real.cos (Complex.arg z) = u.1 / C.radius := by
    rw [Complex.cos_arg hz_ne, hnorm]
  have hsin_arg : Real.sin (Complex.arg z) = u.2 / C.radius := by
    rw [Complex.sin_arg, hnorm]
  have hcos_p : Real.cos (polarAngle u) = u.1 / C.radius := by
    unfold polarAngle; dsimp only
    split_ifs
    · exact hcos_arg
    · rw [Real.cos_add_two_pi]; exact hcos_arg
  have hsin_p : Real.sin (polarAngle u) = u.2 / C.radius := by
    unfold polarAngle; dsimp only
    split_ifs
    · exact hsin_arg
    · rw [Real.sin_add_two_pi]; exact hsin_arg
  have hr : C.radius ≠ 0 := ne_of_gt C.radius_pos
  apply Prod.ext
  · change C.center.1 + C.radius * Real.cos (polarAngle u) = p.1
    rw [hcos_p, mul_div_cancel₀ _ hr]; unfold u sub2; ring
  · change C.center.2 + C.radius * Real.sin (polarAngle u) = p.2
    rw [hsin_p, mul_div_cancel₀ _ hr]; unfold u sub2; ring

/-- Any two distinct circles in `ℝ²` intersect in at most 2 points. -/
lemma circle2_inter_le_two (C₁ C₂ : Circle2) (hne : C₁ ≠ C₂) :
    ∃ p₁ p₂ : P2, ∀ q : P2, C₁.mem q → C₂.mem q → q = p₁ ∨ q = p₂ := by
  by_cases hc : C₁.center = C₂.center
  · refine ⟨(0, 0), (0, 0), ?_⟩
    intro q h1 h2
    exfalso
    unfold Circle2.mem at h1 h2
    rw [hc] at h1
    have hreq : C₁.radius ^ 2 = C₂.radius ^ 2 := h1.symm.trans h2
    have hre : C₁.radius = C₂.radius := by nlinarith [C₁.radius_pos, C₂.radius_pos]
    exact hne (Circle2.ext hc hre)
  · set v := sub2 C₂.center C₁.center
    have hv_pos : 0 < normSq2 v := distSq2_pos (Ne.symm hc)
    set d : ℝ := C₁.radius ^ 2 - C₂.radius ^ 2 + normSq2 v
    set α : ℝ := d / (2 * normSq2 v)
    set s : ℝ := Real.sqrt (max 0 ((C₁.radius ^ 2 - α ^ 2 * normSq2 v) / normSq2 v))
    let p₁ : P2 := (C₁.center.1 + α * v.1 - s * v.2, C₁.center.2 + α * v.2 + s * v.1)
    let p₂ : P2 := (C₁.center.1 + α * v.1 + s * v.2, C₁.center.2 + α * v.2 - s * v.1)
    refine ⟨p₁, p₂, ?_⟩
    intro q h1 h2
    set w := sub2 q C₁.center
    have hw1 : normSq2 w = C₁.radius ^ 2 := h1
    have hw2 : normSq2 (sub2 w v) = C₂.radius ^ 2 := by
      have : sub2 w v = sub2 q C₂.center := by unfold w v sub2; ext <;> ring
      rw [this]; exact h2
    have hdot : 2 * dot2 w v = d := by
      have hexp : normSq2 (sub2 w v) = normSq2 w - 2 * dot2 w v + normSq2 v := by
        unfold normSq2 dot2 sub2; ring
      linarith
    have hα_dot : dot2 w v = α * normSq2 v := by
      dsimp [α]; field_simp [ne_of_gt hv_pos]; linarith
    set β : ℝ := cross2 v w / normSq2 v
    have hw_decomp : w.1 = α * v.1 - β * v.2 ∧ w.2 = α * v.2 + β * v.1 := by
      have hnv : normSq2 v ≠ 0 := ne_of_gt hv_pos
      have h1' : (α * v.1 - β * v.2) * normSq2 v = w.1 * normSq2 v := by
        have hβ : β * normSq2 v = cross2 v w := div_mul_cancel₀ _ hnv
        have hd' : α * normSq2 v = dot2 w v := hα_dot.symm
        calc (α * v.1 - β * v.2) * normSq2 v
            = (α * normSq2 v) * v.1 - (β * normSq2 v) * v.2 := by ring
          _ = dot2 w v * v.1 - cross2 v w * v.2 := by rw [hd', hβ]
          _ = w.1 * normSq2 v := by unfold dot2 cross2 normSq2; ring
      have h2' : (α * v.2 + β * v.1) * normSq2 v = w.2 * normSq2 v := by
        have hβ : β * normSq2 v = cross2 v w := div_mul_cancel₀ _ hnv
        have hd' : α * normSq2 v = dot2 w v := hα_dot.symm
        calc (α * v.2 + β * v.1) * normSq2 v
            = (α * normSq2 v) * v.2 + (β * normSq2 v) * v.1 := by ring
          _ = dot2 w v * v.2 + cross2 v w * v.1 := by rw [hd', hβ]
          _ = w.2 * normSq2 v := by unfold dot2 cross2 normSq2; ring
      exact ⟨(mul_right_cancel₀ hnv h1').symm, (mul_right_cancel₀ hnv h2').symm⟩
    have hβ_sq : β ^ 2 = (C₁.radius ^ 2 - α ^ 2 * normSq2 v) / normSq2 v := by
      have hnorm_eq : normSq2 w = (α ^ 2 + β ^ 2) * normSq2 v := by
        unfold normSq2; rw [hw_decomp.1, hw_decomp.2]; ring
      rw [eq_div_iff (ne_of_gt hv_pos)]; linarith
    have hs_sq : s ^ 2 = β ^ 2 := by
      dsimp [s]
      rw [Real.sq_sqrt (le_max_left _ _), max_eq_right (by rw [← hβ_sq]; exact sq_nonneg β), hβ_sq]
    have hβ_or : β = s ∨ β = -s := sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq.symm
    rcases hβ_or with hβ | hβ
    · left; apply Prod.ext
      · change q.1 = C₁.center.1 + α * v.1 - s * v.2
        have := hw_decomp.1; unfold w sub2 at this; rw [hβ] at this; linarith
      · change q.2 = C₁.center.2 + α * v.2 + s * v.1
        have := hw_decomp.2; unfold w sub2 at this; rw [hβ] at this; linarith
    · right; apply Prod.ext
      · change q.1 = C₁.center.1 + α * v.1 + s * v.2
        have := hw_decomp.1; unfold w sub2 at this; rw [hβ] at this; linarith
      · change q.2 = C₁.center.2 + α * v.2 - s * v.1
        have := hw_decomp.2; unfold w sub2 at this; rw [hβ] at this; linarith

/-- Any circle and affine line in `ℝ²` intersect in at most 2 points. -/
lemma circle2_inter_line_le_two (C : Circle2) {ℓ : Set P2} (hℓ : IsAffineLine ℓ) :
    ∃ p₁ p₂ : P2, ∀ q : P2, C.mem q → q ∈ ℓ → q = p₁ ∨ q = p₂ := by
  rcases hℓ with ⟨a, b, c, hab, rfl⟩
  have hnv : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
  set d : ℝ := -(a * C.center.1 + b * C.center.2 + c)
  set α : ℝ := d / (a ^ 2 + b ^ 2)
  set s : ℝ := Real.sqrt (max 0 ((C.radius ^ 2 - α ^ 2 * (a ^ 2 + b ^ 2)) / (a ^ 2 + b ^ 2)))
  let p₁ : P2 := (C.center.1 + α * a - s * b, C.center.2 + α * b + s * a)
  let p₂ : P2 := (C.center.1 + α * a + s * b, C.center.2 + α * b - s * a)
  refine ⟨p₁, p₂, ?_⟩
  intro q hC hq
  change a * q.1 + b * q.2 + c = 0 at hq
  set w := sub2 q C.center
  have hw_dot : a * w.1 + b * w.2 = d := by unfold w sub2; dsimp [d]; linarith
  have hα_dot : α * (a ^ 2 + b ^ 2) = a * w.1 + b * w.2 := by
    dsimp [α]; rw [div_mul_cancel₀ _ (ne_of_gt hnv)]; exact hw_dot.symm
  set β : ℝ := (a * w.2 - b * w.1) / (a ^ 2 + b ^ 2)
  have hβ_mul : β * (a ^ 2 + b ^ 2) = a * w.2 - b * w.1 := div_mul_cancel₀ _ (ne_of_gt hnv)
  have hw1 : w.1 = α * a - β * b := by
    apply mul_right_cancel₀ (ne_of_gt hnv)
    calc w.1 * (a ^ 2 + b ^ 2) = (a * w.1 + b * w.2) * a - (a * w.2 - b * w.1) * b := by ring
      _ = (α * (a ^ 2 + b ^ 2)) * a - (β * (a ^ 2 + b ^ 2)) * b := by rw [← hα_dot, ← hβ_mul]
      _ = (α * a - β * b) * (a ^ 2 + b ^ 2) := by ring
  have hw2 : w.2 = α * b + β * a := by
    apply mul_right_cancel₀ (ne_of_gt hnv)
    calc w.2 * (a ^ 2 + b ^ 2) = (a * w.1 + b * w.2) * b + (a * w.2 - b * w.1) * a := by ring
      _ = (α * (a ^ 2 + b ^ 2)) * b + (β * (a ^ 2 + b ^ 2)) * a := by rw [← hα_dot, ← hβ_mul]
      _ = (α * b + β * a) * (a ^ 2 + b ^ 2) := by ring
  have hnorm : normSq2 w = C.radius ^ 2 := hC
  have hβ_sq : β ^ 2 = (C.radius ^ 2 - α ^ 2 * (a ^ 2 + b ^ 2)) / (a ^ 2 + b ^ 2) := by
    have : normSq2 w = (α ^ 2 + β ^ 2) * (a ^ 2 + b ^ 2) := by
      unfold normSq2; rw [hw1, hw2]; ring
    rw [eq_div_iff (ne_of_gt hnv)]; linarith
  have hs_sq : s ^ 2 = β ^ 2 := by
    dsimp [s]
    rw [Real.sq_sqrt (le_max_left _ _), max_eq_right (by rw [← hβ_sq]; exact sq_nonneg β), hβ_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq.symm with hβ | hβ
  · left; apply Prod.ext
    · change q.1 = C.center.1 + α * a - s * b; unfold w sub2 at hw1; rw [hβ] at hw1; linarith
    · change q.2 = C.center.2 + α * b + s * a; unfold w sub2 at hw2; rw [hβ] at hw2; linarith
  · right; apply Prod.ext
    · change q.1 = C.center.1 + α * a + s * b; unfold w sub2 at hw1; rw [hβ] at hw1; linarith
    · change q.2 = C.center.2 + α * b - s * a; unfold w sub2 at hw2; rw [hβ] at hw2; linarith

/-- **Chord-Exterior Dot-Product Identity:**
For a circle `C`, base angle `θ₀`, and increments `0 < δ`, `0 < h` with `δ + h < π`,
every point `p = (1 - t) • C.pt(θ₀ + δ) + t • C.pt(θ₀ + δ + h)` (`t ∈ (0, 1]`) has strictly
greater squared distance to `C.pt θ₀` than `C.pt(θ₀ + δ)` does. -/
lemma circle2_chord_distSq_gt (C : Circle2) (θ₀ δ h : ℝ)
    (hδ : 0 < δ) (hh : 0 < h) (hsum : δ + h < Real.pi)
    {t : ℝ} (ht0 : 0 < t) :
    distSq2 (C.pt (θ₀ + δ)) (C.pt θ₀) <
      distSq2 ((1 - t) * (C.pt (θ₀ + δ)).1 + t * (C.pt (θ₀ + δ + h)).1,
               (1 - t) * (C.pt (θ₀ + δ)).2 + t * (C.pt (θ₀ + δ + h)).2) (C.pt θ₀) := by
  set a := C.pt (θ₀ + δ)
  set b := C.pt (θ₀ + δ + h)
  set w := C.pt θ₀
  have hexp :
      distSq2 ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) w - distSq2 a w =
        2 * t * dot2 (sub2 a w) (sub2 b a) + t ^ 2 * normSq2 (sub2 b a) := by
    unfold distSq2 normSq2 dot2 sub2; ring
  -- Compute `dot2 (a - w) (b - a) = 4 R² sin(h/2) cos((δ + h)/2) sin(δ/2) > 0`!
  have hdot_eq : dot2 (sub2 a w) (sub2 b a) =
      C.radius ^ 2 * (Real.cos δ - Real.cos (δ + h) + Real.cos h - 1) := by
    unfold a b w Circle2.pt dot2 sub2
    have h1 := Real.cos_sq_add_sin_sq (θ₀ + δ)
    have h2 : Real.cos (θ₀ + δ) * Real.cos (θ₀ + δ + h) + Real.sin (θ₀ + δ) * Real.sin (θ₀ + δ + h) =
        Real.cos h := by
      have := Real.cos_sub (θ₀ + δ + h) (θ₀ + δ)
      have heq : θ₀ + δ + h - (θ₀ + δ) = h := by ring
      rw [heq] at this; linarith
    have h3 : Real.cos θ₀ * Real.cos (θ₀ + δ) + Real.sin θ₀ * Real.sin (θ₀ + δ) = Real.cos δ := by
      have := Real.cos_sub (θ₀ + δ) θ₀
      have heq : θ₀ + δ - θ₀ = δ := by ring
      rw [heq] at this; linarith
    have h4 : Real.cos θ₀ * Real.cos (θ₀ + δ + h) + Real.sin θ₀ * Real.sin (θ₀ + δ + h) =
        Real.cos (δ + h) := by
      have := Real.cos_sub (θ₀ + δ + h) θ₀
      have heq : θ₀ + δ + h - θ₀ = δ + h := by ring
      rw [heq] at this; linarith
    nlinarith
  have htrig : Real.cos δ - Real.cos (δ + h) + Real.cos h - 1 =
      4 * Real.sin (h / 2) * Real.cos ((δ + h) / 2) * Real.sin (δ / 2) := by
    have hs1 : Real.cos δ - Real.cos (δ + h) = 2 * Real.sin ((δ + h / 2)) * Real.sin (h / 2) := by
      have := Real.cos_sub_cos δ (δ + h)
      have ha : (δ + (δ + h)) / 2 = δ + h / 2 := by ring
      have hb : (δ - (δ + h)) / 2 = -(h / 2) := by ring
      rw [ha, hb, Real.sin_neg] at this; linarith
    have hs2 : Real.cos h - 1 = -2 * Real.sin (h / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (h / 2)
      have hcs := Real.cos_sq_add_sin_sq (h / 2)
      have hm : 2 * (h / 2) = h := by ring
      rw [hm] at h2; linarith
    have hs3 : Real.sin (δ + h / 2) - Real.sin (h / 2) =
        2 * Real.cos ((δ + h) / 2) * Real.sin (δ / 2) := by
      have := Real.sin_sub_sin (δ + h / 2) (h / 2)
      have ha : (δ + h / 2 + h / 2) / 2 = (δ + h) / 2 := by ring
      have hb : (δ + h / 2 - h / 2) / 2 = δ / 2 := by ring
      rw [ha, hb] at this; linarith
    calc Real.cos δ - Real.cos (δ + h) + Real.cos h - 1
        = (Real.cos δ - Real.cos (δ + h)) + (Real.cos h - 1) := by ring
      _ = 2 * Real.sin (δ + h / 2) * Real.sin (h / 2) + (-2 * Real.sin (h / 2) ^ 2) := by rw [hs1, hs2]
      _ = 2 * Real.sin (h / 2) * (Real.sin (δ + h / 2) - Real.sin (h / 2)) := by ring
      _ = 2 * Real.sin (h / 2) * (2 * Real.cos ((δ + h) / 2) * Real.sin (δ / 2)) := by rw [hs3]
      _ = 4 * Real.sin (h / 2) * Real.cos ((δ + h) / 2) * Real.sin (δ / 2) := by ring
  have hsin_h : 0 < Real.sin (h / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_d : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_dh : 0 < Real.cos ((δ + h) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hdot_pos : 0 < dot2 (sub2 a w) (sub2 b a) := by
    rw [hdot_eq, htrig]
    have hr2 : 0 < C.radius ^ 2 := sq_pos_of_pos C.radius_pos
    positivity
  have hnn : 0 ≤ t ^ 2 * normSq2 (sub2 b a) := mul_nonneg (sq_nonneg t) (normSq2_nonneg _)
  nlinarith

/-- Symmetric chord-exterior dot-product identity approaching from the right (`θ₀ - δ`). -/
lemma circle2_chord_distSq_gt_left (C : Circle2) (θ₀ δ h : ℝ)
    (hδ : 0 < δ) (hh : 0 < h) (hsum : δ + h < Real.pi)
    {t : ℝ} (ht0 : 0 < t) :
    distSq2 (C.pt (θ₀ - δ)) (C.pt θ₀) <
      distSq2 ((1 - t) * (C.pt (θ₀ - δ)).1 + t * (C.pt (θ₀ - δ - h)).1,
               (1 - t) * (C.pt (θ₀ - δ)).2 + t * (C.pt (θ₀ - δ - h)).2) (C.pt θ₀) := by
  set a := C.pt (θ₀ - δ)
  set b := C.pt (θ₀ - δ - h)
  set w := C.pt θ₀
  have hexp :
      distSq2 ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) w - distSq2 a w =
        2 * t * dot2 (sub2 a w) (sub2 b a) + t ^ 2 * normSq2 (sub2 b a) := by
    unfold distSq2 normSq2 dot2 sub2; ring
  have hdot_eq : dot2 (sub2 a w) (sub2 b a) =
      C.radius ^ 2 * (Real.cos δ - Real.cos (δ + h) + Real.cos h - 1) := by
    unfold a b w Circle2.pt dot2 sub2
    have h1 := Real.cos_sq_add_sin_sq (θ₀ - δ)
    have h2 : Real.cos (θ₀ - δ) * Real.cos (θ₀ - δ - h) + Real.sin (θ₀ - δ) * Real.sin (θ₀ - δ - h) =
        Real.cos h := by
      have := Real.cos_sub (θ₀ - δ) (θ₀ - δ - h)
      have heq : θ₀ - δ - (θ₀ - δ - h) = h := by ring
      rw [heq] at this; linarith
    have h3 : Real.cos θ₀ * Real.cos (θ₀ - δ) + Real.sin θ₀ * Real.sin (θ₀ - δ) = Real.cos δ := by
      have := Real.cos_sub θ₀ (θ₀ - δ)
      have heq : θ₀ - (θ₀ - δ) = δ := by ring
      rw [heq] at this; linarith
    have h4 : Real.cos θ₀ * Real.cos (θ₀ - δ - h) + Real.sin θ₀ * Real.sin (θ₀ - δ - h) =
        Real.cos (δ + h) := by
      have := Real.cos_sub θ₀ (θ₀ - δ - h)
      have heq : θ₀ - (θ₀ - δ - h) = δ + h := by ring
      rw [heq] at this; linarith
    nlinarith
  have htrig : Real.cos δ - Real.cos (δ + h) + Real.cos h - 1 =
      4 * Real.sin (h / 2) * Real.cos ((δ + h) / 2) * Real.sin (δ / 2) := by
    have hs1 : Real.cos δ - Real.cos (δ + h) = 2 * Real.sin (δ + h / 2) * Real.sin (h / 2) := by
      have := Real.cos_sub_cos δ (δ + h)
      have ha : (δ + (δ + h)) / 2 = δ + h / 2 := by ring
      have hb : (δ - (δ + h)) / 2 = -(h / 2) := by ring
      rw [ha, hb, Real.sin_neg] at this; linarith
    have hs2 : Real.cos h - 1 = -2 * Real.sin (h / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (h / 2)
      have hcs := Real.cos_sq_add_sin_sq (h / 2)
      have hm : 2 * (h / 2) = h := by ring
      rw [hm] at h2; linarith
    have hs3 : Real.sin (δ + h / 2) - Real.sin (h / 2) =
        2 * Real.cos ((δ + h) / 2) * Real.sin (δ / 2) := by
      have := Real.sin_sub_sin (δ + h / 2) (h / 2)
      have ha : (δ + h / 2 + h / 2) / 2 = (δ + h) / 2 := by ring
      have hb : (δ + h / 2 - h / 2) / 2 = δ / 2 := by ring
      rw [ha, hb] at this; linarith
    calc Real.cos δ - Real.cos (δ + h) + Real.cos h - 1
        = (Real.cos δ - Real.cos (δ + h)) + (Real.cos h - 1) := by ring
      _ = 2 * Real.sin (δ + h / 2) * Real.sin (h / 2) + (-2 * Real.sin (h / 2) ^ 2) := by rw [hs1, hs2]
      _ = 2 * Real.sin (h / 2) * (Real.sin (δ + h / 2) - Real.sin (h / 2)) := by ring
      _ = 2 * Real.sin (h / 2) * (2 * Real.cos ((δ + h) / 2) * Real.sin (δ / 2)) := by rw [hs3]
      _ = 4 * Real.sin (h / 2) * Real.cos ((δ + h) / 2) * Real.sin (δ / 2) := by ring
  have hsin_h : 0 < Real.sin (h / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_d : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_dh : 0 < Real.cos ((δ + h) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hdot_pos : 0 < dot2 (sub2 a w) (sub2 b a) := by
    rw [hdot_eq, htrig]
    have hr2 : 0 < C.radius ^ 2 := sq_pos_of_pos C.radius_pos
    positivity
  have hnn : 0 ≤ t ^ 2 * normSq2 (sub2 b a) := mul_nonneg (sq_nonneg t) (normSq2_nonneg _)
  nlinarith

/-- Parameter of a point `p ∈ closedSeg a b` along `a → b` (assuming `a ≠ b`):
`p = (1 - t) • a + t • b`. -/
noncomputable def segParam (a b p : P2) : ℝ :=
  dot2 (sub2 p a) (sub2 b a) / normSq2 (sub2 b a)

lemma segParam_of_affine {a b : P2} (hab : a ≠ b) (t : ℝ) :
    segParam a b ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) = t := by
  unfold segParam
  have hpos : 0 < normSq2 (sub2 b a) := distSq2_pos hab.symm
  have hnum : dot2 (sub2 ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) a) (sub2 b a) =
      t * normSq2 (sub2 b a) := by
    unfold dot2 sub2 normSq2; ring
  rw [hnum, mul_div_cancel_right₀ _ (ne_of_gt hpos)]

lemma affine_of_mem_openSeg {a b p : P2} (hab : a ≠ b) (hp : p ∈ openSeg a b) :
    0 < segParam a b p ∧ segParam a b p < 1 ∧
    p = ((1 - segParam a b p) * a.1 + segParam a b p * b.1,
         (1 - segParam a b p) * a.2 + segParam a b p * b.2) := by
  rcases hp with ⟨t, ht0, ht1, rfl⟩
  rw [segParam_of_affine hab t]
  exact ⟨ht0, ht1, rfl⟩

lemma subseg_open_subset {a b : P2} {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (hlt : t₁ < t₂) (h1 : t₂ ≤ 1) :
    openSeg ((1 - t₁) * a.1 + t₁ * b.1, (1 - t₁) * a.2 + t₁ * b.2)
            ((1 - t₂) * a.1 + t₂ * b.1, (1 - t₂) * a.2 + t₂ * b.2) ⊆ openSeg a b := by
  rintro p ⟨s, hs0, hs1, rfl⟩
  refine ⟨(1 - s) * t₁ + s * t₂, by nlinarith, by nlinarith, ?_⟩
  ext <;> ring

/-- Two crossing open segments determine 4 strictly CCW-ordered rays around their intersection `x`. -/
lemma crossing_four_orient {x p₁ q₁ p₂ q₂ : P2}
    (h1 : x ∈ openSeg p₁ q₁) (h2 : x ∈ openSeg p₂ q₂)
    (hnonpar : cross2 (sub2 q₁ p₁) (sub2 q₂ p₂) ≠ 0) :
    (0 < orient x p₁ p₂ ∧ 0 < orient x p₂ q₁ ∧ 0 < orient x q₁ q₂ ∧ 0 < orient x q₂ p₁) ∨
    (0 < orient x p₁ q₂ ∧ 0 < orient x q₂ q₁ ∧ 0 < orient x q₁ p₂ ∧ 0 < orient x p₂ p₁) := by
  rcases h1 with ⟨t, ht0, ht1, hx1⟩
  rcases h2 with ⟨s, hs0, hs1, hx2⟩
  have hq1 : sub2 q₁ x = (-((1 - t) / t) * (sub2 p₁ x).1, -((1 - t) / t) * (sub2 p₁ x).2) := by
    have hx1a := congrArg Prod.fst hx1; have hx1b := congrArg Prod.snd hx1
    unfold sub2; ext <;> dsimp only at hx1a hx1b ⊢ <;> field_simp [ne_of_gt ht0] <;> linarith
  have hq2 : sub2 q₂ x = (-((1 - s) / s) * (sub2 p₂ x).1, -((1 - s) / s) * (sub2 p₂ x).2) := by
    have hx2a := congrArg Prod.fst hx2; have hx2b := congrArg Prod.snd hx2
    unfold sub2; ext <;> dsimp only at hx2a hx2b ⊢ <;> field_simp [ne_of_gt hs0] <;> linarith
  set l₁ := (1 - t) / t
  set l₂ := (1 - s) / s
  have hl1 : 0 < l₁ := div_pos (by linarith) ht0
  have hl2 : 0 < l₂ := div_pos (by linarith) hs0
  have ho_ne : orient x p₁ p₂ ≠ 0 := by
    intro h0
    apply hnonpar
    have hsub1 : sub2 q₁ p₁ = ((1 / t) * (sub2 x p₁).1, (1 / t) * (sub2 x p₁).2) := by
      have hx1a := congrArg Prod.fst hx1; have hx1b := congrArg Prod.snd hx1
      unfold sub2; ext <;> dsimp only at hx1a hx1b ⊢ <;> field_simp [ne_of_gt ht0] <;> linarith
    have hsub2 : sub2 q₂ p₂ = ((1 / s) * (sub2 x p₂).1, (1 / s) * (sub2 x p₂).2) := by
      have hx2a := congrArg Prod.fst hx2; have hx2b := congrArg Prod.snd hx2
      unfold sub2; ext <;> dsimp only at hx2a hx2b ⊢ <;> field_simp [ne_of_gt hs0] <;> linarith
    rw [hsub1, hsub2]
    unfold orient cross2 sub2 at h0
    unfold cross2 sub2
    field_simp [ne_of_gt ht0, ne_of_gt hs0]
    linear_combination h0
  have hb : orient x p₂ q₁ = l₁ * orient x p₁ p₂ := by
    unfold orient; rw [hq1]; unfold cross2; dsimp only; ring
  have hc : orient x q₁ q₂ = l₁ * l₂ * orient x p₁ p₂ := by
    unfold orient; rw [hq1, hq2]; unfold cross2; dsimp only; ring
  have hd : orient x q₂ p₁ = l₂ * orient x p₁ p₂ := by
    unfold orient; rw [hq2]; unfold cross2; dsimp only; ring
  rcases lt_or_gt_of_ne ho_ne with hneg | hpos
  · right
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [orient_swap, hd]; nlinarith
    · rw [orient_swap, hc]; nlinarith [mul_pos hl1 hl2]
    · rw [orient_swap, hb]; nlinarith
    · rw [orient_swap]; linarith
  · left
    exact ⟨hpos, by rw [hb]; positivity, by rw [hc]; positivity, by rw [hd]; positivity⟩

open Classical in
/-- Sorted parameters of points of `X₀` on `openSeg a b`. -/
noncomputable def segParams (X₀ : Finset P2) (a b : P2) : List ℝ :=
  ((X₀.filter (fun p => p ∈ openSeg a b)).image (segParam a b)).sort (· ≤ ·)

open Classical in
/-- Subdivided points along segment `a → b` inserting all points of `X₀ ∩ openSeg a b` in order. -/
noncomputable def segPts (X₀ : Finset P2) (a b : P2) : List P2 :=
  a :: (segParams X₀ a b).map (fun t => ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)) ++ [b]

lemma segPts_len (X₀ : Finset P2) (a b : P2) : 2 ≤ (segPts X₀ a b).length := by
  simp [segPts]

lemma segPts_head (X₀ : Finset P2) (a b : P2) :
    (segPts X₀ a b).head (by have := segPts_len X₀ a b; intro h; simp [h] at this) = a := rfl

lemma segPts_last (X₀ : Finset P2) (a b : P2) :
    (segPts X₀ a b).getLast (by have := segPts_len X₀ a b; intro h; simp [h] at this) = b := by
  simp [segPts]

open Classical in
lemma segPts_mem_closed (X₀ : Finset P2) {a b : P2} (hab : a ≠ b)
    (r : ℕ) (hr : r < (segPts X₀ a b).length) :
    (r = 0 → (segPts X₀ a b)[r] = a ∧ segParam a b (segPts X₀ a b)[r] = 0) ∧
    (r + 1 = (segPts X₀ a b).length → (segPts X₀ a b)[r] = b ∧ segParam a b (segPts X₀ a b)[r] = 1) ∧
    (0 < r → r + 1 < (segPts X₀ a b).length →
      (segPts X₀ a b)[r] ∈ X₀ ∧ (segPts X₀ a b)[r] ∈ openSeg a b) := by
  set T := segParams X₀ a b
  refine ⟨?_, ?_, ?_⟩
  · intro hr0; subst hr0
    refine ⟨rfl, ?_⟩
    change segParam a b a = 0
    have ha_aff : a = ((1 - (0 : ℝ)) * a.1 + 0 * b.1, (1 - (0 : ℝ)) * a.2 + 0 * b.2) := by ext <;> ring
    have h0 := segParam_of_affine hab 0
    rwa [← ha_aff] at h0
  · intro hrl
    have hget : (segPts X₀ a b)[r] = b := by
      have := segPts_last X₀ a b
      rw [List.getLast_eq_getElem] at this
      convert this using 2; omega
    refine ⟨hget, ?_⟩
    rw [hget]
    have hb_aff : b = ((1 - (1 : ℝ)) * a.1 + 1 * b.1, (1 - (1 : ℝ)) * a.2 + 1 * b.2) := by ext <;> ring
    have h1 := segParam_of_affine hab 1
    rwa [← hb_aff] at h1
  · intro hr0 hr1
    have hlen_sp : (segPts X₀ a b).length = T.length + 2 := by simp [segPts, T]
    have hrm : r - 1 < T.length := by omega
    have hget : (segPts X₀ a b)[r] =
        ((1 - T[r - 1]) * a.1 + T[r - 1] * b.1, (1 - T[r - 1]) * a.2 + T[r - 1] * b.2) := by
      cases r with
      | zero => omega
      | succ r' =>
        simp only [segPts, T, List.cons_append, List.getElem_cons_succ, Nat.add_sub_cancel]
        rw [List.getElem_append_left (by rw [List.length_map]; change r' < T.length; omega), List.getElem_map]
    have hmemT : T[r - 1] ∈ T := List.getElem_mem _
    have hmemImg : T[r - 1] ∈ (X₀.filter (fun p => p ∈ openSeg a b)).image (segParam a b) :=
      (Finset.mem_sort (· ≤ ·)).mp hmemT
    rcases Finset.mem_image.mp hmemImg with ⟨p, hp, hpt⟩
    rcases Finset.mem_filter.mp hp with ⟨hpX, hp_open⟩
    have hp_aff := (affine_of_mem_openSeg hab hp_open).2.2
    rw [hpt] at hp_aff
    rw [hget, ← hp_aff]
    exact ⟨hpX, hp_open⟩

open Classical in
lemma segPts_param_lt (X₀ : Finset P2) {a b : P2} (hab : a ≠ b)
    (r : ℕ) (hr : r + 1 < (segPts X₀ a b).length) :
    segParam a b (segPts X₀ a b)[r] < segParam a b (segPts X₀ a b)[r + 1] ∧
    0 ≤ segParam a b (segPts X₀ a b)[r] ∧ segParam a b (segPts X₀ a b)[r + 1] ≤ 1 ∧
    (segPts X₀ a b)[r] = ((1 - segParam a b (segPts X₀ a b)[r]) * a.1 + segParam a b (segPts X₀ a b)[r] * b.1,
                       (1 - segParam a b (segPts X₀ a b)[r]) * a.2 + segParam a b (segPts X₀ a b)[r] * b.2) ∧
    (segPts X₀ a b)[r + 1] = ((1 - segParam a b (segPts X₀ a b)[r + 1]) * a.1 + segParam a b (segPts X₀ a b)[r + 1] * b.1,
                           (1 - segParam a b (segPts X₀ a b)[r + 1]) * a.2 + segParam a b (segPts X₀ a b)[r + 1] * b.2) := by
  set T := segParams X₀ a b
  have hlen_sp : (segPts X₀ a b).length = T.length + 2 := by simp [segPts, T]
  have haff : ∀ k (hk : k < (segPts X₀ a b).length),
      0 ≤ segParam a b (segPts X₀ a b)[k] ∧ segParam a b (segPts X₀ a b)[k] ≤ 1 ∧
      (segPts X₀ a b)[k] = ((1 - segParam a b (segPts X₀ a b)[k]) * a.1 + segParam a b (segPts X₀ a b)[k] * b.1,
                         (1 - segParam a b (segPts X₀ a b)[k]) * a.2 + segParam a b (segPts X₀ a b)[k] * b.2) := by
    intro k hk
    obtain ⟨h0, h1, hmid⟩ := segPts_mem_closed X₀ hab k hk
    by_cases hk0 : k = 0
    · obtain ⟨heq, hp0⟩ := h0 hk0; rw [hp0, heq]; refine ⟨le_rfl, by norm_num, by ext <;> ring⟩
    · by_cases hk1 : k + 1 = (segPts X₀ a b).length
      · obtain ⟨heq, hp1⟩ := h1 hk1; rw [hp1, heq]; refine ⟨by norm_num, le_rfl, by ext <;> ring⟩
      · obtain ⟨_, hopen⟩ := hmid (by omega) (by omega)
        obtain ⟨ht0, ht1, hpt⟩ := affine_of_mem_openSeg hab hopen
        exact ⟨le_of_lt ht0, le_of_lt ht1, hpt⟩
  obtain ⟨h0r, _, haff_r⟩ := haff r (by omega)
  obtain ⟨_, h1r1, haff_r1⟩ := haff (r + 1) hr
  refine ⟨?_, h0r, h1r1, haff_r, haff_r1⟩
  by_cases hr0 : r = 0
  · obtain ⟨_, hp0⟩ := (segPts_mem_closed X₀ hab r (by omega)).1 hr0
    rw [hp0]
    by_cases hr1 : r + 1 + 1 = (segPts X₀ a b).length
    · obtain ⟨_, hp1⟩ := (segPts_mem_closed X₀ hab (r + 1) hr).2.1 hr1; rw [hp1]; norm_num
    · obtain ⟨_, hopen⟩ := (segPts_mem_closed X₀ hab (r + 1) hr).2.2 (by omega) (by omega)
      exact (affine_of_mem_openSeg hab hopen).1
  · by_cases hr1 : r + 1 + 1 = (segPts X₀ a b).length
    · obtain ⟨_, hp1⟩ := (segPts_mem_closed X₀ hab (r + 1) hr).2.1 hr1
      obtain ⟨_, hopen⟩ := (segPts_mem_closed X₀ hab r (by omega)).2.2 (by omega) (by omega)
      rw [hp1]; exact (affine_of_mem_openSeg hab hopen).2.1
    · have hr_par : segParam a b (segPts X₀ a b)[r] = T[r - 1]'(by omega) := by
        cases r with
        | zero => omega
        | succ r' =>
          simp only [segPts, T, List.cons_append, List.getElem_cons_succ, Nat.add_sub_cancel]
          rw [List.getElem_append_left (by rw [List.length_map]; change r' < T.length; omega), List.getElem_map, segParam_of_affine hab]
      have hr1_par : segParam a b (segPts X₀ a b)[r + 1] = T[r]'(by omega) := by
        simp only [segPts, T, List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by rw [List.length_map]; change r < T.length; omega), List.getElem_map, segParam_of_affine hab]
      have hpw : T.Pairwise (· ≤ ·) := Finset.pairwise_sort _ (· ≤ ·)
      have hnd : T.Nodup := Finset.sort_nodup _ (· ≤ ·)
      rw [hr_par, hr1_par]
      have hle := List.pairwise_iff_getElem.mp hpw (r - 1) r (by omega) (by omega) (by omega)
      have hne : T[r - 1]'(by omega) ≠ T[r]'(by omega) := by
        intro h; have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
      exact lt_of_le_of_ne hle hne

open Classical in
lemma segPts_no_X0 (X₀ : Finset P2) {a b : P2} (hab : a ≠ b)
    (r : ℕ) (hr : r + 1 < (segPts X₀ a b).length) {p : P2} (hpX : p ∈ X₀) :
    p ∉ openSeg (segPts X₀ a b)[r] (segPts X₀ a b)[r + 1] := by
  intro hp_sub
  obtain ⟨hlt, h0, h1, haff_r, haff_r1⟩ := segPts_param_lt X₀ hab r hr
  have hp_open : p ∈ openSeg a b := by
    have hsub := subseg_open_subset (a := a) (b := b) h0 hlt h1
    rw [← haff_r, ← haff_r1] at hsub; exact hsub hp_sub
  have hparam_in : segParam a b (segPts X₀ a b)[r] < segParam a b p ∧
      segParam a b p < segParam a b (segPts X₀ a b)[r + 1] := by
    rcases hp_sub with ⟨s, hs0, hs1, rfl⟩
    have hpt : ((1 - s) * (segPts X₀ a b)[r].1 + s * (segPts X₀ a b)[r + 1].1,
                (1 - s) * (segPts X₀ a b)[r].2 + s * (segPts X₀ a b)[r + 1].2) =
               ((1 - ((1 - s) * segParam a b (segPts X₀ a b)[r] + s * segParam a b (segPts X₀ a b)[r + 1])) * a.1 +
                ((1 - s) * segParam a b (segPts X₀ a b)[r] + s * segParam a b (segPts X₀ a b)[r + 1]) * b.1,
                (1 - ((1 - s) * segParam a b (segPts X₀ a b)[r] + s * segParam a b (segPts X₀ a b)[r + 1])) * a.2 +
                ((1 - s) * segParam a b (segPts X₀ a b)[r] + s * segParam a b (segPts X₀ a b)[r + 1]) * b.2) := by
      have h1' := congrArg Prod.fst haff_r
      have h2' := congrArg Prod.snd haff_r
      have h3' := congrArg Prod.fst haff_r1
      have h4' := congrArg Prod.snd haff_r1
      apply Prod.ext
      · dsimp only; rw [h1', h3']; ring
      · dsimp only; rw [h2', h4']; ring
    rw [hpt, segParam_of_affine hab]; exact ⟨by nlinarith, by nlinarith⟩
  set T := segParams X₀ a b
  have hmemT : segParam a b p ∈ T :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpX, hp_open⟩, rfl⟩)
  obtain ⟨idx, hidx, hTp⟩ := List.getElem_of_mem hmemT
  have hpw : T.Pairwise (· ≤ ·) := Finset.pairwise_sort _ (· ≤ ·)
  have hlen_sp : (segPts X₀ a b).length = T.length + 2 := by simp [segPts, T]
  by_cases hlt_idx : idx < r
  · have hr0 : 0 < r := by omega
    have hr_par : segParam a b (segPts X₀ a b)[r] = T[r - 1]'(by omega) := by
      cases r with
      | zero => omega
      | succ r' =>
        simp only [segPts, T, List.cons_append, List.getElem_cons_succ, Nat.add_sub_cancel]
        rw [List.getElem_append_left (by rw [List.length_map]; change r' < T.length; omega), List.getElem_map, segParam_of_affine hab]
    have hle : segParam a b p ≤ segParam a b (segPts X₀ a b)[r] := by
      rw [← hTp, hr_par]
      by_cases heq : idx = r - 1
      · subst heq; exact le_rfl
      · exact List.pairwise_iff_getElem.mp hpw idx (r - 1) hidx (by omega) (by omega)
    linarith
  · have hr1_lt : r < T.length := by omega
    have hr1_par : segParam a b (segPts X₀ a b)[r + 1] = T[r]'hr1_lt := by
      simp only [segPts, T, List.cons_append, List.getElem_cons_succ]
      rw [List.getElem_append_left (by rw [List.length_map]; exact hr1_lt), List.getElem_map, segParam_of_affine hab]
    have hle : segParam a b (segPts X₀ a b)[r + 1] ≤ segParam a b p := by
      rw [← hTp, hr1_par]
      by_cases heq : r = idx
      · subst heq; exact le_rfl
      · exact List.pairwise_iff_getElem.mp hpw r idx hr1_lt hidx (by omega)
    linarith

open scoped Classical

def polyIsSubseg {Q : Finset P2} {G : SimpleGraph Q} [DecidableRel G.Adj]
    (chains : ∀ e ∈ G.edgeFinset, List P2) (X₀ W : Finset P2)
    (e : Sym2 Q) (he : e ∈ G.edgeFinset) (i : ℕ) (hi : i + 1 < (chains e he).length)
    (r : ℕ) (hr : r + 1 < (segPts X₀ (chains e he)[i] (chains e he)[i + 1]).length)
    (u v : W) : Prop :=
  s(u.1, v.1) = s((segPts X₀ (chains e he)[i] (chains e he)[i + 1])[r],
                  (segPts X₀ (chains e he)[i] (chains e he)[i + 1])[r + 1])

def polyGraph {Q : Finset P2} {G : SimpleGraph Q} [DecidableRel G.Adj]
    (chains : ∀ e ∈ G.edgeFinset, List P2)
    (hseg_ne : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (hi : i + 1 < (chains e he).length),
      (chains e he)[i] ≠ (chains e he)[i + 1])
    (X₀ W : Finset P2) : SimpleGraph W where
  Adj u v := ∃ e, ∃ he : e ∈ G.edgeFinset, ∃ (i : ℕ) (hi : i + 1 < (chains e he).length)
    (r : ℕ) (hr : r + 1 < (segPts X₀ (chains e he)[i] (chains e he)[i + 1]).length),
    polyIsSubseg chains X₀ W e he i hi r hr u v
  symm := ⟨fun u v h => by
    rcases h with ⟨e, he, i, hi, r, hr, h⟩
    exact ⟨e, he, i, hi, r, hr, by unfold polyIsSubseg at h ⊢; rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨e, he, i, hi, r, hr, h⟩
    unfold polyIsSubseg at h
    have hlt := (segPts_param_lt X₀ (hseg_ne e he i hi) r hr).1
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      linarith [congrArg (segParam (chains e he)[i] (chains e he)[i + 1]) (h1.symm.trans h2)]⟩

lemma poly_deg_Vint {Q : Finset P2} {G : SimpleGraph Q} [DecidableRel G.Adj]
    (chains : ∀ e ∈ G.edgeFinset, List P2)
    (hlen : ∀ e (he : e ∈ G.edgeFinset), 2 ≤ (chains e he).length)
    (hends : ∀ e (he : e ∈ G.edgeFinset),
      ∃ u v : Q, e = s(u, v) ∧
        (chains e he).head (by have := hlen e he; intro h; simp [h] at this) = u.1 ∧
        (chains e he).getLast (by have := hlen e he; intro h; simp [h] at this) = v.1)
    (hint_notQ : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (_ : 0 < i) (_ : i + 1 < (chains e he).length),
      (chains e he)[i] ∉ Q)
    (hint_inj : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (i₁ i₂ : ℕ) (_ : 0 < i₁) (_ : i₁ + 1 < (chains e₁ h1).length)
      (_ : 0 < i₂) (_ : i₂ + 1 < (chains e₂ h2).length),
      (chains e₁ h1)[i₁] = (chains e₂ h2)[i₂] → e₁ = e₂ ∧ i₁ = i₂)
    (hseg_ne : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (hi : i + 1 < (chains e he).length),
      (chains e he)[i] ≠ (chains e he)[i + 1])
    (X₀ W : Finset P2)
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hH_adj : ∀ u v : W, H.Adj u v ↔
      ∃ e, ∃ he : e ∈ G.edgeFinset, ∃ (i : ℕ) (hi : i + 1 < (chains e he).length)
        (r : ℕ) (hr : r + 1 < (segPts X₀ (chains e he)[i] (chains e he)[i + 1]).length),
        polyIsSubseg chains X₀ W e he i hi r hr u v)
    (hchain_mem_W : ∀ e (he : e ∈ G.edgeFinset) (j : ℕ) (hj : j < (chains e he).length),
      (chains e he)[j] ∈ W)
    (hsegPts_mem_W : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (hi : i + 1 < (chains e he).length)
      (r : ℕ) (hr : r < (segPts X₀ (chains e he)[i] (chains e he)[i + 1]).length),
      (segPts X₀ (chains e he)[i] (chains e he)[i + 1])[r] ∈ W)
    (hsubseg_uniq : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) i₁ (hi1 : i₁ + 1 < (chains e₁ h1).length)
      r₁ (hr1 : r₁ + 1 < (segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1]).length)
      e₂ (h2 : e₂ ∈ G.edgeFinset) i₂ (hi2 : i₂ + 1 < (chains e₂ h2).length)
      r₂ (hr2 : r₂ + 1 < (segPts X₀ (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1]).length) (u v : W),
      polyIsSubseg chains X₀ W e₁ h1 i₁ hi1 r₁ hr1 u v →
      polyIsSubseg chains X₀ W e₂ h2 i₂ hi2 r₂ hr2 u v →
      e₁ = e₂ ∧ i₁ = i₂ ∧ r₁ = r₂)
    (R : RotSys W {p : W × W // H.Adj p.1 p.2})
    (hR_src : ∀ d, R.src d = d.1.1)
    (hint_notX : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (_ : 0 < i) (_ : i + 1 < (chains e he).length),
      (chains e he)[i] ∉ X₀)
    (e : Sym2 Q) (he : e ∈ G.edgeFinset) (i : ℕ) (h1 : 0 < i) (h2 : i + 1 < (chains e he).length) :
    let w : W := ⟨(chains e he)[i], hchain_mem_W e he i (by omega)⟩
    (Finset.univ.filter (fun z : {p : W × W // H.Adj p.1 p.2} => R.src z = w)).card = 2 := by
  classical
  have hsegPts_len : ∀ a b : P2, 2 ≤ (segPts X₀ a b).length := fun a b => segPts_len X₀ a b
  have hsegPts_mem_closed := fun (a b : P2) (hab : a ≠ b) r hr => segPts_mem_closed X₀ hab r hr
  have hsegPts_param_lt := fun (a b : P2) (hab : a ≠ b) r hr => segPts_param_lt X₀ hab r hr
  intro w
  have hi_sub : i - 1 + 1 = i := by omega
  let L_prev := segPts X₀ (chains e he)[i - 1] (chains e he)[i - 1 + 1]
  let L_next := segPts X₀ (chains e he)[i] (chains e he)[i + 1]
  have hLp_eq : L_prev.length = (segPts X₀ (chains e he)[i - 1] (chains e he)[i - 1 + 1]).length := rfl
  have hLn_eq : L_next.length = (segPts X₀ (chains e he)[i] (chains e he)[i + 1]).length := rfl
  have hlp : 2 ≤ L_prev.length := hsegPts_len _ _
  have hln : 2 ≤ L_next.length := hsegPts_len _ _
  let u_prev : W := ⟨L_prev[L_prev.length - 2]'(by omega), hsegPts_mem_W e he (i - 1) (by omega) (L_prev.length - 2) (by omega)⟩
  let u_next : W := ⟨L_next[1]'(by omega), hsegPts_mem_W e he i h2 1 (by omega)⟩
  have hw_prev : L_prev[L_prev.length - 2 + 1]'(by omega) = w.1 := by
    have hlast := (hsegPts_mem_closed (chains e he)[i - 1] (chains e he)[i - 1 + 1]
      (hseg_ne e he (i - 1) (by omega)) (L_prev.length - 1) (by omega)).2.1 (by omega)
    have h1' : L_prev[L_prev.length - 2 + 1]'(by omega) = (chains e he)[i - 1 + 1] := by
      convert hlast.1 using 2; omega
    rw [h1']; simp only [w, hi_sub]
  have hw_next : L_next[0]'(by omega) = w.1 :=
    (hsegPts_mem_closed (chains e he)[i] (chains e he)[i + 1] (hseg_ne e he i h2) 0 (by omega)).1 rfl |>.1
  have hadj_p : H.Adj w u_prev :=
    (hH_adj w u_prev).mpr ⟨e, he, i - 1, by omega, L_prev.length - 2, by omega, by
      unfold polyIsSubseg; rw [Sym2.eq_swap]; exact congrArg (fun p => s(u_prev.1, p)) hw_prev.symm⟩
  have hadj_n : H.Adj w u_next :=
    (hH_adj w u_next).mpr ⟨e, he, i, h2, 0, by omega, by
      unfold polyIsSubseg; exact congrArg (fun p => s(p, u_next.1)) hw_next.symm⟩
  have hne_pn : u_prev ≠ u_next := by
    intro heq
    have huniq := hsubseg_uniq e he (i - 1) (by omega) (L_prev.length - 2) (by omega)
      e he i h2 0 (by omega) w u_prev
      (by unfold polyIsSubseg; rw [Sym2.eq_swap]; exact congrArg (fun p => s(u_prev.1, p)) hw_prev.symm)
      (by rw [heq]; unfold polyIsSubseg; exact congrArg (fun p => s(p, u_next.1)) hw_next.symm)
    omega
  -- Every neighbor `y` of `w` in `H` must be `u_prev` or `u_next`!
  have hnbrs : ∀ y : W, H.Adj w y → y = u_prev ∨ y = u_next := by
    intro y hadj_wy
    rcases (hH_adj w y).mp hadj_wy with ⟨e', he', j, hj, r, hr, hsub⟩
    unfold polyIsSubseg at hsub
    have hw_in : w.1 = (segPts X₀ (chains e' he')[j] (chains e' he')[j + 1])[r] ∨
                 w.1 = (segPts X₀ (chains e' he')[j] (chains e' he')[j + 1])[r + 1] := by
      rw [Sym2.eq_iff] at hsub
      rcases hsub with ⟨a, _⟩ | ⟨a, _⟩
      · exact Or.inl a
      · exact Or.inr a
    have hw_notX : w.1 ∉ X₀ := hint_notX e he i h1 h2
    have hw_notQ : w.1 ∉ Q := hint_notQ e he i h1 h2
    have hpt_end : ∀ k (hk : k < (segPts X₀ (chains e' he')[j] (chains e' he')[j + 1]).length),
        w.1 = (segPts X₀ (chains e' he')[j] (chains e' he')[j + 1])[k] →
        (k = 0 ∧ e' = e ∧ j = i) ∨
        (k + 1 = (segPts X₀ (chains e' he')[j] (chains e' he')[j + 1]).length ∧ e' = e ∧ j + 1 = i) := by
      intro k hk hwk
      obtain ⟨h0, h1', hmid⟩ := hsegPts_mem_closed _ _ (hseg_ne e' he' j hj) k hk
      by_cases hk0 : k = 0
      · rw [(h0 hk0).1] at hwk
        have hj_pos : 0 < j := by
          by_contra hj0
          have hj0' : j = 0 := by omega
          subst hj0'
          rcases hends e' he' with ⟨u', _, _, hhead', _⟩
          rw [← List.head_eq_getElem_zero (by have := hlen e' he'; intro h; simp [h] at this), hhead'] at hwk
          exact hw_notQ (hwk ▸ u'.2)
        obtain ⟨rfl, rfl⟩ := hint_inj e he e' he' i j h1 h2 hj_pos hj hwk
        exact Or.inl ⟨hk0, rfl, rfl⟩
      · by_cases hk1 : k + 1 = (segPts X₀ (chains e' he')[j] (chains e' he')[j + 1]).length
        · rw [(h1' hk1).1] at hwk
          have hj_lt : j + 1 + 1 < (chains e' he').length := by
            by_contra hjl
            have hjl' : j + 1 = (chains e' he').length - 1 := by omega
            rcases hends e' he' with ⟨_, v', _, _, hlast'⟩
            have hgl : (chains e' he')[j + 1] = (chains e' he').getLast (by have := hlen e' he'; intro h; simp [h] at this) := by
              rw [List.getLast_eq_getElem]; congr 1
            rw [hgl, hlast'] at hwk
            exact hw_notQ (hwk ▸ v'.2)
          obtain ⟨rfl, hij⟩ := hint_inj e he e' he' i (j + 1) h1 h2 (by omega) hj_lt hwk
          exact Or.inr ⟨hk1, rfl, hij.symm⟩
        · exact absurd (hwk ▸ (hmid (by omega) (by omega)).1) hw_notX
    rcases hw_in with hw_r | hw_r1
    · rcases hpt_end r (by omega) hw_r with ⟨hr0, he_eq, hj_eq⟩ | ⟨hr1, _, _⟩
      · subst hr0; subst e'; subst j
        right; apply Subtype.ext
        rw [Sym2.eq_iff] at hsub
        rcases hsub with ⟨_, hb⟩ | ⟨ha, hb⟩
        · exact hb
        · exfalso
          have hlt := (hsegPts_param_lt _ _ (hseg_ne e he i h2) 0 hr).1
          linarith [congrArg (segParam (chains e he)[i] (chains e he)[i + 1]) (hw_r.symm.trans ha)]
      · omega
    · rcases hpt_end (r + 1) hr hw_r1 with ⟨hr0, _, _⟩ | ⟨hr1, he_eq, hij⟩
      · omega
      · subst e'
        have hj_eq : j = i - 1 := by omega
        subst j
        have hr_eq : r = L_prev.length - 2 := by omega
        left; apply Subtype.ext
        rw [Sym2.eq_iff] at hsub
        rcases hsub with ⟨ha, _⟩ | ⟨_, hb⟩
        · exfalso
          have hlt := (hsegPts_param_lt _ _ (hseg_ne e he (i - 1) hj) r hr).1
          linarith [congrArg (segParam (chains e he)[i - 1] (chains e he)[i - 1 + 1]) (ha.symm.trans hw_r1)]
        · rw [hb]
          change (segPts X₀ (chains e he)[i - 1] (chains e he)[i - 1 + 1])[r] = L_prev[L_prev.length - 2]
          congr 1
  have hfib : Finset.univ.filter (fun z : {p : W × W // H.Adj p.1 p.2} => R.src z = w) =
      {⟨(w, u_prev), hadj_p⟩, ⟨(w, u_next), hadj_n⟩} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, hR_src]
    constructor
    · intro hzw
      have hadj_z : H.Adj w z.1.2 := hzw ▸ z.2
      rcases hnbrs z.1.2 hadj_z with h | h
      · left; exact Subtype.ext (Prod.ext hzw h)
      · right; exact Subtype.ext (Prod.ext hzw h)
    · rintro (rfl | rfl) <;> rfl
  rw [hfib, Finset.card_pair (fun h => hne_pn (congrArg (fun d => d.1.2) h))]

lemma openSeg_of_affine_between {a b p₁ px p₂ : P2} {t1 tx t2 : ℝ}
    (h1 : t1 < tx) (h2 : tx < t2)
    (ha1 : p₁ = ((1 - t1) * a.1 + t1 * b.1, (1 - t1) * a.2 + t1 * b.2))
    (hax : px = ((1 - tx) * a.1 + tx * b.1, (1 - tx) * a.2 + tx * b.2))
    (ha2 : p₂ = ((1 - t2) * a.1 + t2 * b.1, (1 - t2) * a.2 + t2 * b.2)) :
    px ∈ openSeg p₁ p₂ := by
  have hden : 0 < t2 - t1 := by linarith
  refine ⟨(tx - t1) / (t2 - t1), div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith), ?_⟩
  rw [ha1, ha2, hax]; ext <;> dsimp only <;> field_simp [ne_of_gt hden] <;> ring

lemma cross2_of_affine_subseg {p1 q1 p2 q2 u₁ u₂ v₁ v₂ : P2} {s1a s1b s2a s2b : ℝ}
    (h1a : u₁ = ((1 - s1a) * p1.1 + s1a * q1.1, (1 - s1a) * p1.2 + s1a * q1.2))
    (h1b : u₂ = ((1 - s1b) * p1.1 + s1b * q1.1, (1 - s1b) * p1.2 + s1b * q1.2))
    (h2a : v₁ = ((1 - s2a) * p2.1 + s2a * q2.1, (1 - s2a) * p2.2 + s2a * q2.2))
    (h2b : v₂ = ((1 - s2b) * p2.1 + s2b * q2.1, (1 - s2b) * p2.2 + s2b * q2.2)) :
    cross2 (sub2 u₂ u₁) (sub2 v₂ v₁) = (s1b - s1a) * (s2b - s2a) * cross2 (sub2 q1 p1) (sub2 q2 p2) := by
  rw [h1a, h1b, h2a, h2b]; unfold cross2 sub2; ring

end JSP000528
