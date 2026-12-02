import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# JSP-000620 (Erdős Problem #754): Favorite Distances in ℝ⁴

**Original Problem ([Er94b], Erdős Problem #754):**
Let `f(n)` be maximal such that there exists a set `A` of `n` points in `ℝ⁴` in which every
`x ∈ A` has at least `f(n)` points in `A` equidistant from `x`. Is it true that
`f(n) ≤ n / 2 + O(1)`?

**Resolution (Avis–Erdős–Pach [AEP88], Swanepoel [Sw13]):**
Yes. In fact, Swanepoel [Sw13] (Theorem A) proved that for every finite set `S ⊂ ℝ⁴` of
`n` points and every positive distance assignment `r : S → (0, ∞)`,
  `∑ x ∈ S, |{y ∈ S : dist x y = r x}| ≤ (1 / 2) * n ^ 2 + O(n)`,
which immediately yields `f(n) ≤ n / 2 + O(1)`.

## Self-Contained Proof Overview
1. **4D Euclidean Geometry of Orthogonal Circles (`orthogonal_circles_of_K33`):**
   - No 3 collinear points can be equidistant from any point in `ℝ⁴`.
   - Any 3 non-collinear points `a₁, a₂, a₃` lie on a unique circle `C₁` in their affine 2-plane
     `o + V₁` (with `dim V₁ = 2`), and every point at unit distance from all three lies on an
     orthogonal circle `C₂` in `o + V₁ᗮ` (with `dim V₁ᗮ = 2`) satisfying `r₁² + r₂² = 1`.
   - Any point outside `C₂` has at most 2 unit-distance neighbors in `C₁` (and symmetrically
     for `C₂`), which simultaneously bounds both external and internal circle degrees by `2`.
2. **Kővári–Sós–Turán for `K_{10, 10}` (`exists_K10_10_of_min_degree`):**
   - Any graph on `n ≥ 600000` vertices with minimum degree `≥ n / 2` contains a `K_{10, 10}`.
3. **Unit-Distance Upper Bound in `ℝ⁴` (`unit_distance_R4_bound`):**
   - By induction on `n = |S|`: if some vertex has `2 * deg v ≤ n + 4`, delete it; otherwise
     every vertex has `2 * deg v ≥ n + 5`, forcing a `K_{10, 10}`, hence two orthogonal circles
     `C₁, C₂` with `|S₁|, |S₂| ≥ 10`. Averaging degrees from `S₁` and `S₂` into `T = S \ (S₁ ∪ S₂)`
     yields `5 (deg a + deg b) ≤ 5 n + 20`, contradicting `deg a + deg b ≥ n + 5`.
   - Hence `2 * u_dir(S) ≤ n ^ 2 + 2 * C * n` for all finite `S ⊂ ℝ⁴`.
4. **Swanepoel Theorem A (`swanepoel_theorem_A_R4`) and Erdős #754 (`erdos_754`):**
   - Partition `S` into fibers `S_ρ = {x ∈ S : r x = ρ}`. Within each fiber `S_ρ`, scaling by `ρ⁻¹`
     gives `2 * e_r(S_ρ, S_ρ) ≤ |S_ρ|² + 2 C |S_ρ|`. Between distinct fibers `S_ρ, S_ρ'`, at most
     one direction of each pair `(x, y)` can realize its chosen distance, giving
     `e_r(S_ρ, S_ρ') + e_r(S_ρ', S_ρ) ≤ |S_ρ| * |S_ρ'|`. Summing yields
     `2 * e_r(S) ≤ n² + 2 C n`, hence `e_r(S) ≤ n² / 2 + C n` and `f(n) ≤ n / 2 + C`.
-/

namespace JSP000620

open scoped RealInnerProductSpace

/-- Four-dimensional Euclidean space `ℝ⁴`. -/
abbrev Pt4 := EuclideanSpace ℝ (Fin 4)

/-- Directed unit-distance count `|{(x, y) ∈ S × S : dist x y = 1}|`. -/
noncomputable def dirUnitDistCount (S : Finset Pt4) : ℕ :=
  ∑ x ∈ S, (S.filter (fun y => dist x y = 1)).card

/-- Directed favorite-distance count `∑ x ∈ S, |{y ∈ S : dist x y = r x}|`. -/
noncomputable def favDistCount (S : Finset Pt4) (r : Pt4 → ℝ) : ℕ :=
  ∑ x ∈ S, (S.filter (fun y => dist x y = r x)).card

/-- Explicit constant from the Kővári–Sós–Turán base threshold `N₀ = 600000`. -/
def K0 : ℕ := 600000 ^ 2

/-- Explicit linear-error constant `C₁ = 6 + 2 * K0`. -/
def C1 : ℕ := 6 + 2 * K0

/-! ### Part 1: 4D Euclidean Geometry of Spheres and Orthogonal Circles -/

private lemma norm_sub_sq_eq (x y : Pt4) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
  rw [norm_sub_sq_real]

private lemma dist_eq_iff_norm_sq {x y : Pt4} {r : ℝ} (hr : 0 ≤ r) :
    dist x y = r ↔ ‖x - y‖ ^ 2 = r ^ 2 := by
  rw [dist_eq_norm]
  constructor
  · intro h; rw [h]
  · intro h
    have h1 : 0 ≤ ‖x - y‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖x - y‖ - r)]

/-- No three distinct points equidistant from `x` can be collinear: `a₂ - a₁` and `a₃ - a₁`
are linearly independent over `ℝ`. -/
private lemma linIndep_of_equidist {a₁ a₂ a₃ x : Pt4} {r : ℝ}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hd1 : ‖a₁ - x‖ ^ 2 = r) (hd2 : ‖a₂ - x‖ ^ 2 = r) (hd3 : ‖a₃ - x‖ ^ 2 = r) :
    LinearIndependent ℝ ![a₂ - a₁, a₃ - a₁] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • (a₂ - a₁) + g 1 • (a₃ - a₁) = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hu : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have hv : a₃ - a₁ ≠ 0 := sub_ne_zero.mpr h13.symm
  by_cases h0 : g 0 = 0
  · have h1 : g 1 = 0 := by
      rw [h0, zero_smul, zero_add] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hv
    intro i; fin_cases i <;> assumption
  · by_cases h1 : g 1 = 0
    · rw [h1, zero_smul, add_zero] at hsum
      exact absurd ((smul_eq_zero.mp hsum).resolve_right hu) h0
    · -- Write `a₃ - a₁ = t • (a₂ - a₁)` with `t = -g 0 / g 1`.
      set t : ℝ := -(g 0 / g 1)
      have hrel : a₃ - a₁ = t • (a₂ - a₁) := by
        have h' : g 1 • (a₃ - a₁) = (-g 0) • (a₂ - a₁) := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_right hsum
        have h'' := congrArg (fun z : Pt4 => (g 1)⁻¹ • z) h'
        simp only [smul_smul, inv_mul_cancel₀ h1, one_smul] at h''
        convert h'' using 2
        dsimp only [t]; ring
      have ht0 : t ≠ 0 := by
        dsimp only [t]; exact neg_ne_zero.mpr (div_ne_zero h0 h1)
      have ht1 : t ≠ 1 := by
        intro ht1
        rw [ht1, one_smul] at hrel
        exact h23 (sub_left_inj.mp hrel).symm
      -- Expand `‖a₂ - x‖² = ‖(a₂ - a₁) + (a₁ - x)‖²` and `‖a₃ - x‖² = ‖t(a₂ - a₁) + (a₁ - x)‖²`.
      have heq2 : ‖a₂ - a₁‖ ^ 2 + 2 * ⟪a₂ - a₁, a₁ - x⟫ = 0 := by
        have hdecomp : a₂ - x = (a₂ - a₁) + (a₁ - x) := by abel
        have hsq := norm_add_sq_real (a₂ - a₁) (a₁ - x)
        rw [← hdecomp, hd2, hd1] at hsq
        linarith
      have heq3 : t ^ 2 * ‖a₂ - a₁‖ ^ 2 + 2 * t * ⟪a₂ - a₁, a₁ - x⟫ = 0 := by
        have hdecomp : a₃ - x = t • (a₂ - a₁) + (a₁ - x) := by
          rw [← hrel]; abel
        have hsq := norm_add_sq_real (t • (a₂ - a₁)) (a₁ - x)
        rw [← hdecomp, hd3, hd1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_left] at hsq
        linarith
      have hnorm_pos : 0 < ‖a₂ - a₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
      exfalso
      have hmul : t * (t - 1) * ‖a₂ - a₁‖ ^ 2 = 0 := by linear_combination heq3 - t * heq2
      rcases mul_eq_zero.mp hmul with hmul' | hzero
      · rcases mul_eq_zero.mp hmul' with ht0' | ht1'
        · exact ht0 ht0'
        · exact ht1 (sub_eq_zero.mp ht1')
      · linarith

/-- The Gram determinant of two linearly independent vectors in `ℝ⁴` is strictly positive. -/
private lemma gram_det_pos {u v : Pt4} (hli : LinearIndependent ℝ ![u, v]) :
    0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  have hu : u ≠ 0 := by
    intro h0
    have h := Fintype.linearIndependent_iff.mp hli ![1, 0]
    have hsum : ∑ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i • ![u, v] i = 0 := by
      simp [Fin.sum_univ_two, h0]
    exact one_ne_zero (h hsum 0)
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  set c : ℝ := ⟪u, v⟫ / ‖u‖ ^ 2
  have hw_ne : v - c • u ≠ 0 := by
    intro h0
    have h := Fintype.linearIndependent_iff.mp hli ![-c, 1]
    have hsum : ∑ i : Fin 2, (![-c, 1] : Fin 2 → ℝ) i • ![u, v] i = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        neg_smul, one_smul]
      rw [add_comm, ← sub_eq_add_neg]; exact h0
    exact one_ne_zero (h hsum 1)
  have hw_pos : 0 < ‖v - c • u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have hcalc : ‖u‖ ^ 2 * ‖v - c • u‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      real_inner_comm]
    dsimp only [c]
    field_simp [ne_of_gt hu2]
    ring
  rw [← hcalc]
  exact mul_pos hu2 hw_pos

/-- Given three distinct points `a₁, a₂, a₃` with `a₂ - a₁, a₃ - a₁` linearly independent,
there exist a unique circumcenter `o` in their affine 2-plane and radius squared `r₁ > 0`
such that `aᵢ - o ∈ span {a₂ - a₁, a₃ - a₁}` and `‖aᵢ - o‖² = r₁` for `i = 1, 2, 3`. -/
private lemma exists_circumcenter {a₁ a₂ a₃ : Pt4} (h12 : a₁ ≠ a₂)
    (hli : LinearIndependent ℝ ![a₂ - a₁, a₃ - a₁]) :
    ∃ (o : Pt4) (r₁ : ℝ), 0 < r₁ ∧
      (let V₁ : Submodule ℝ Pt4 := Submodule.span ℝ {a₂ - a₁, a₃ - a₁}
       a₁ - o ∈ V₁ ∧ a₂ - o ∈ V₁ ∧ a₃ - o ∈ V₁ ∧
       ‖a₁ - o‖ ^ 2 = r₁ ∧ ‖a₂ - o‖ ^ 2 = r₁ ∧ ‖a₃ - o‖ ^ 2 = r₁) := by
  set u := a₂ - a₁
  set v := a₃ - a₁
  set V₁ : Submodule ℝ Pt4 := Submodule.span ℝ {u, v}
  set Δ := ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2
  have hΔ : 0 < Δ := gram_det_pos hli
  have hΔne : Δ ≠ 0 := ne_of_gt hΔ
  set s : ℝ := (‖v‖ ^ 2 * ‖u‖ ^ 2 - ⟪u, v⟫ * ‖v‖ ^ 2) / (2 * Δ)
  set t : ℝ := (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ * ‖u‖ ^ 2) / (2 * Δ)
  set w : Pt4 := s • u + t • v
  set o : Pt4 := a₁ + w
  have hs1 : 2 * (s * ‖u‖ ^ 2 + t * ⟪u, v⟫) = ‖u‖ ^ 2 := by
    dsimp only [s, t]; field_simp [hΔne]; dsimp only [Δ]; ring
  have hs2 : 2 * (s * ⟪u, v⟫ + t * ‖v‖ ^ 2) = ‖v‖ ^ 2 := by
    dsimp only [s, t]; field_simp [hΔne]; dsimp only [Δ]; ring
  have hu_mem : u ∈ V₁ := Submodule.subset_span (by simp)
  have hv_mem : v ∈ V₁ := Submodule.subset_span (by simp)
  have hw_mem : w ∈ V₁ := Submodule.add_mem V₁ (Submodule.smul_mem V₁ s hu_mem)
    (Submodule.smul_mem V₁ t hv_mem)
  have ha1 : a₁ - o = -w := by dsimp only [o]; abel
  have ha2 : a₂ - o = u - w := by dsimp only [o, u]; abel
  have ha3 : a₃ - o = v - w := by dsimp only [o, v]; abel
  have hd1 : ‖a₁ - o‖ ^ 2 = ‖w‖ ^ 2 := by rw [ha1, norm_neg]
  have hd2 : ‖a₂ - o‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [ha2, norm_sub_sq_real]
    have hin : ⟪u, w⟫ = s * ‖u‖ ^ 2 + t * ⟪u, v⟫ := by
      dsimp only [w]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hin]; linarith
  have hd3 : ‖a₃ - o‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [ha3, norm_sub_sq_real]
    have hin : ⟪v, w⟫ = s * ⟪u, v⟫ + t * ‖v‖ ^ 2 := by
      dsimp only [w]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm]
    rw [hin]; linarith
  have hr1 : 0 < ‖w‖ ^ 2 := by
    by_contra hle
    have h0 : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
    have hw0 : w = 0 := norm_eq_zero.mp h0
    have ha1o : a₁ = o := by dsimp only [o]; rw [hw0, add_zero]
    have ha2o : a₂ = o := by
      have : ‖a₂ - o‖ = 0 := by nlinarith [hd2, norm_nonneg (a₂ - o), h0]
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    exact h12 (ha1o.trans ha2o.symm)
  refine ⟨o, ‖w‖ ^ 2, hr1, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, hd1, hd2, hd3⟩
  · rw [ha1]; exact Submodule.neg_mem V₁ hw_mem
  · rw [ha2]; exact Submodule.sub_mem V₁ hu_mem hw_mem
  · rw [ha3]; exact Submodule.sub_mem V₁ hv_mem hw_mem

/-- The span of two linearly independent vectors in `ℝ⁴` has `finrank = 2`. -/
private lemma finrank_span_pair {u v : Pt4} (hli : LinearIndependent ℝ ![u, v]) :
    Module.finrank ℝ (Submodule.span ℝ ({u, v} : Set Pt4)) = 2 := by
  have hrange : Set.range ![u, v] = ({u, v} : Set Pt4) := by
    ext x; simp [eq_comm]; tauto
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Two linearly independent vectors inside a 2-dimensional subspace span that subspace. -/
private lemma span_pair_eq_of_finrank_two {V : Submodule ℝ Pt4} (hdim : Module.finrank ℝ V = 2)
    {u v : Pt4} (hu : u ∈ V) (hv : v ∈ V) (hli : LinearIndependent ℝ ![u, v]) :
    Submodule.span ℝ ({u, v} : Set Pt4) = V := by
  have hle : Submodule.span ℝ ({u, v} : Set Pt4) ≤ V := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl) <;> assumption
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_pair hli, hdim])

/-- If `x` is at distance `1` from three distinct points on the circle
`C(V, o, r) = {p : p - o ∈ V ∧ ‖p - o‖² = r}` (where `dim V = 2`), then
`x - o ∈ Vᗮ` and `‖x - o‖² = 1 - r`. -/
private lemma unit_nbr_of_three_on_circle {V : Submodule ℝ Pt4} (hdim : Module.finrank ℝ V = 2)
    {o x p₁ p₂ p₃ : Pt4} {r : ℝ}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (hp1V : p₁ - o ∈ V) (hp2V : p₂ - o ∈ V) (hp3V : p₃ - o ∈ V)
    (hp1r : ‖p₁ - o‖ ^ 2 = r) (hp2r : ‖p₂ - o‖ ^ 2 = r) (hp3r : ‖p₃ - o‖ ^ 2 = r)
    (hx1 : dist x p₁ = 1) (hx2 : dist x p₂ = 1) (hx3 : dist x p₃ = 1) :
    x - o ∈ Vᗮ ∧ ‖x - o‖ ^ 2 = 1 - r := by
  have hd1 : ‖p₁ - x‖ ^ 2 = 1 := by
    rw [dist_comm] at hx1; exact (dist_eq_iff_norm_sq zero_le_one).mp hx1 |>.trans (by norm_num)
  have hd2 : ‖p₂ - x‖ ^ 2 = 1 := by
    rw [dist_comm] at hx2; exact (dist_eq_iff_norm_sq zero_le_one).mp hx2 |>.trans (by norm_num)
  have hd3 : ‖p₃ - x‖ ^ 2 = 1 := by
    rw [dist_comm] at hx3; exact (dist_eq_iff_norm_sq zero_le_one).mp hx3 |>.trans (by norm_num)
  have hli := linIndep_of_equidist h12 h13 h23 hd1 hd2 hd3
  have huV : p₂ - p₁ ∈ V := by
    have : p₂ - p₁ = (p₂ - o) - (p₁ - o) := by abel
    rw [this]; exact Submodule.sub_mem V hp2V hp1V
  have hvV : p₃ - p₁ ∈ V := by
    have : p₃ - p₁ = (p₃ - o) - (p₁ - o) := by abel
    rw [this]; exact Submodule.sub_mem V hp3V hp1V
  have hspan : Submodule.span ℝ ({p₂ - p₁, p₃ - p₁} : Set Pt4) = V :=
    span_pair_eq_of_finrank_two hdim huV hvV hli
  have horth_u : ⟪p₂ - p₁, x - o⟫ = 0 := by
    have h1 := norm_sub_sq_real (p₁ - o) (x - o)
    have h2 := norm_sub_sq_real (p₂ - o) (x - o)
    have he1 : (p₁ - o) - (x - o) = p₁ - x := by abel
    have he2 : (p₂ - o) - (x - o) = p₂ - x := by abel
    rw [he1, hd1, hp1r] at h1
    rw [he2, hd2, hp2r] at h2
    have hsub : p₂ - p₁ = (p₂ - o) - (p₁ - o) := by abel
    rw [hsub, inner_sub_left]
    linarith
  have horth_v : ⟪p₃ - p₁, x - o⟫ = 0 := by
    have h1 := norm_sub_sq_real (p₁ - o) (x - o)
    have h3 := norm_sub_sq_real (p₃ - o) (x - o)
    have he1 : (p₁ - o) - (x - o) = p₁ - x := by abel
    have he3 : (p₃ - o) - (x - o) = p₃ - x := by abel
    rw [he1, hd1, hp1r] at h1
    rw [he3, hd3, hp3r] at h3
    have hsub : p₃ - p₁ = (p₃ - o) - (p₁ - o) := by abel
    rw [hsub, inner_sub_left]
    linarith
  have hxV : x - o ∈ Vᗮ := by
    rw [← hspan, Submodule.mem_orthogonal]
    intro z hz
    rw [Submodule.mem_span_pair] at hz
    rcases hz with ⟨α, β, rfl⟩
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth_u, horth_v]
    ring
  have hxnorm : ‖x - o‖ ^ 2 = 1 - r := by
    have h1 := norm_sub_sq_real (p₁ - o) (x - o)
    have he1 : (p₁ - o) - (x - o) = p₁ - x := by abel
    have hin0 : ⟪p₁ - o, x - o⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hp1V hxV
    rw [he1, hd1, hp1r, hin0] at h1
    linarith
  exact ⟨hxV, hxnorm⟩

/-- Any point NOT on the dual circle `C(Vᗮ, o, 1 - r)` has at most 2 unit-distance neighbors
in a finite subset of the circle `C(V, o, r)`. -/
private lemma card_unit_nbrs_on_circle_le_two {V : Submodule ℝ Pt4} (hdim : Module.finrank ℝ V = 2)
    {o x : Pt4} {r : ℝ} {M : Finset Pt4}
    (hM : ∀ p ∈ M, p - o ∈ V ∧ ‖p - o‖ ^ 2 = r)
    (hx : ¬ (x - o ∈ Vᗮ ∧ ‖x - o‖ ^ 2 = 1 - r)) :
    (M.filter (fun p => dist x p = 1)).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have h3 : 3 ≤ (M.filter (fun p => dist x p = 1)).card := hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
  rw [Finset.card_eq_three] at hTcard
  rcases hTcard with ⟨p₁, p₂, p₃, h12, h13, h23, rfl⟩
  have hp1 := Finset.mem_filter.mp (hTsub (show p₁ ∈ ({p₁, p₂, p₃} : Finset Pt4) by simp))
  have hp2 := Finset.mem_filter.mp (hTsub (show p₂ ∈ ({p₁, p₂, p₃} : Finset Pt4) by simp))
  have hp3 := Finset.mem_filter.mp (hTsub (show p₃ ∈ ({p₁, p₂, p₃} : Finset Pt4) by simp))
  exact hx (unit_nbr_of_three_on_circle hdim h12 h13 h23
    (hM p₁ hp1.1).1 (hM p₂ hp2.1).1 (hM p₃ hp3.1).1
    (hM p₁ hp1.1).2 (hM p₂ hp2.1).2 (hM p₃ hp3.1).2
    hp1.2 hp2.2 hp3.2)

/-- From any complete bipartite unit-distance subgraph `K_{a, b}` with `a, b ≥ 3` inside `S ⊂ ℝ⁴`,
we obtain two disjoint subsets `S₁, S₂ ⊆ S` with `A ⊆ S₁`, `B ⊆ S₂` such that:
- every `x ∈ S \ S₂` (in particular every `x ∈ S₁` and every `x ∈ S \ (S₁ ∪ S₂)`) has at most 2
  unit-distance neighbors in `S₁`;
- every `x ∈ S \ S₁` (in particular every `x ∈ S₂` and every `x ∈ S \ (S₁ ∪ S₂)`) has at most 2
  unit-distance neighbors in `S₂`. -/
private lemma orthogonal_circle_partition {S A B : Finset Pt4}
    (hAsub : A ⊆ S) (hBsub : B ⊆ S)
    (hA3 : 3 ≤ A.card) (hB3 : 3 ≤ B.card)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, dist a b = 1) :
    ∃ (S₁ S₂ : Finset Pt4),
      S₁ ⊆ S ∧ S₂ ⊆ S ∧ Disjoint S₁ S₂ ∧ A ⊆ S₁ ∧ B ⊆ S₂ ∧
      (∀ x ∈ S, x ∉ S₂ → (S₁.filter (fun p => dist x p = 1)).card ≤ 2) ∧
      (∀ x ∈ S, x ∉ S₁ → (S₂.filter (fun p => dist x p = 1)).card ≤ 2) := by
  classical
  -- Extract 3 distinct points from A and 1 point from B to construct the circumcenter of A.
  obtain ⟨TA, hTAsub, hTAcard⟩ := Finset.exists_subset_card_eq hA3
  rw [Finset.card_eq_three] at hTAcard
  rcases hTAcard with ⟨a₁, a₂, a₃, h12, h13, h23, rfl⟩
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have ha1A : a₁ ∈ A := hTAsub (by simp)
  have ha2A : a₂ ∈ A := hTAsub (by simp)
  have ha3A : a₃ ∈ A := hTAsub (by simp)
  have hliA : LinearIndependent ℝ ![a₂ - a₁, a₃ - a₁] := by
    apply linIndep_of_equidist h12 h13 h23 (x := b₀) (r := 1)
    · exact ((dist_eq_iff_norm_sq zero_le_one).mp (hAB a₁ ha1A b₀ hb₀)).trans (by norm_num)
    · exact ((dist_eq_iff_norm_sq zero_le_one).mp (hAB a₂ ha2A b₀ hb₀)).trans (by norm_num)
    · exact ((dist_eq_iff_norm_sq zero_le_one).mp (hAB a₃ ha3A b₀ hb₀)).trans (by norm_num)
  obtain ⟨o, r₁, hr1_pos, ho⟩ := exists_circumcenter h12 hliA
  set V₁ : Submodule ℝ Pt4 := Submodule.span ℝ ({a₂ - a₁, a₃ - a₁} : Set Pt4)
  have hdimV1 : Module.finrank ℝ V₁ = 2 := finrank_span_pair hliA
  have hdimV1perp : Module.finrank ℝ V₁ᗮ = 2 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal V₁
    rw [finrank_euclideanSpace_fin, hdimV1] at hadd
    omega
  set r₂ : ℝ := 1 - r₁
  -- Every b ∈ B lies on C₂ = {q : q - o ∈ V₁ᗮ ∧ ‖q - o‖² = r₂}.
  have hB_on_C2 : ∀ b ∈ B, b - o ∈ V₁ᗮ ∧ ‖b - o‖ ^ 2 = r₂ := by
    intro b hb
    exact unit_nbr_of_three_on_circle hdimV1 h12 h13 h23
      ho.1 ho.2.1 ho.2.2.1 ho.2.2.2.1 ho.2.2.2.2.1 ho.2.2.2.2.2
      (by rw [dist_comm]; exact hAB a₁ ha1A b hb)
      (by rw [dist_comm]; exact hAB a₂ ha2A b hb)
      (by rw [dist_comm]; exact hAB a₃ ha3A b hb)
  -- Since |B| ≥ 3, extract 3 distinct points of B to prove every a ∈ A lies on C₁.
  obtain ⟨TB, hTBsub, hTBcard⟩ := Finset.exists_subset_card_eq hB3
  rw [Finset.card_eq_three] at hTBcard
  rcases hTBcard with ⟨b₁, b₂, b₃, hb12, hb13, hb23, rfl⟩
  have hb1B : b₁ ∈ B := hTBsub (by simp)
  have hb2B : b₂ ∈ B := hTBsub (by simp)
  have hb3B : b₃ ∈ B := hTBsub (by simp)
  have hV1_eq_perp_perp : V₁ᗮᗮ = V₁ := Submodule.orthogonal_orthogonal V₁
  have hA_on_C1 : ∀ a ∈ A, a - o ∈ V₁ ∧ ‖a - o‖ ^ 2 = r₁ := by
    intro a ha
    have h := unit_nbr_of_three_on_circle hdimV1perp hb12 hb13 hb23
      (hB_on_C2 b₁ hb1B).1 (hB_on_C2 b₂ hb2B).1 (hB_on_C2 b₃ hb3B).1
      (hB_on_C2 b₁ hb1B).2 (hB_on_C2 b₂ hb2B).2 (hB_on_C2 b₃ hb3B).2
      (hAB a ha b₁ hb1B) (hAB a ha b₂ hb2B) (hAB a ha b₃ hb3B)
    rw [hV1_eq_perp_perp] at h
    exact ⟨h.1, by dsimp only [r₂] at h; linarith⟩
  -- Define S₁ = S ∩ C₁ and S₂ = S ∩ C₂.
  let S₁ : Finset Pt4 := S.filter (fun p => p - o ∈ V₁ ∧ ‖p - o‖ ^ 2 = r₁)
  let S₂ : Finset Pt4 := S.filter (fun q => q - o ∈ V₁ᗮ ∧ ‖q - o‖ ^ 2 = r₂)
  have hS1sub : S₁ ⊆ S := Finset.filter_subset _ _
  have hS2sub : S₂ ⊆ S := Finset.filter_subset _ _
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    have hzero : p - o = 0 := by
      have hin : ⟪p - o, p - o⟫ = 0 := Submodule.inner_right_of_mem_orthogonal h1.1 h2.1
      rw [real_inner_self_eq_norm_sq] at hin
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (p - o)])
    rw [hzero, norm_zero] at h1
    linarith
  have hAS1 : A ⊆ S₁ := fun a ha => Finset.mem_filter.mpr ⟨hAsub ha, hA_on_C1 a ha⟩
  have hBS2 : B ⊆ S₂ := fun b hb => Finset.mem_filter.mpr ⟨hBsub hb, hB_on_C2 b hb⟩
  refine ⟨S₁, S₂, hS1sub, hS2sub, hdisj, hAS1, hBS2, ?_, ?_⟩
  · intro x hxS hxnotS2
    have hxnotC2 : ¬ (x - o ∈ V₁ᗮ ∧ ‖x - o‖ ^ 2 = 1 - r₁) := fun h =>
      hxnotS2 (Finset.mem_filter.mpr ⟨hxS, h⟩)
    exact card_unit_nbrs_on_circle_le_two hdimV1 (fun p hp => (Finset.mem_filter.mp hp).2) hxnotC2
  · intro x hxS hxnotS1
    have hxnotC1 : ¬ (x - o ∈ V₁ᗮᗮ ∧ ‖x - o‖ ^ 2 = 1 - r₂) := by
      rw [hV1_eq_perp_perp]
      intro h
      exact hxnotS1 (Finset.mem_filter.mpr ⟨hxS, h.1, by dsimp only [r₂] at h; linarith⟩)
    exact card_unit_nbrs_on_circle_le_two hdimV1perp (fun q hq => (Finset.mem_filter.mp hq).2)
      hxnotC1

/-! ### Part 2: Kővári–Sós–Turán for `K_{10, 10}` under Minimum Degree `≥ n / 2` -/

/-- Exact falling-factorial lower bound for `Nat.choose`:
`3 ^ k * (d.choose k) ≥ n.choose k` whenever `3 * (d - k) ≥ n` (proved cleanly via `descFactorial`). -/
private lemma mul_choose_ge_choose {n d k : ℕ} (hd : n ≤ 3 * (d + 1 - k)) (hk : k ≤ d) :
    n.choose k ≤ 3 ^ k * d.choose k := by
  have hdesc : n.descFactorial k ≤ 3 ^ k * d.descFactorial k := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
      have hstep : n - m ≤ 3 * (d - m) := by omega
      have hih : n.descFactorial m ≤ 3 ^ m * d.descFactorial m := ih (by omega) (by omega)
      calc
        (n - m) * n.descFactorial m
            ≤ (3 * (d - m)) * (3 ^ m * d.descFactorial m) := Nat.mul_le_mul hstep hih
        _ = 3 ^ m * 3 * ((d - m) * d.descFactorial m) := by ring
  have hfac : 0 < k.factorial := Nat.factorial_pos k
  have h1 : k.factorial * n.choose k = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have h2 : k.factorial * d.choose k = d.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose d k).symm
  have hmul : k.factorial * n.choose k ≤ k.factorial * (3 ^ k * d.choose k) := by
    calc
      k.factorial * n.choose k = n.descFactorial k := h1
      _ ≤ 3 ^ k * d.descFactorial k := hdesc
      _ = 3 ^ k * (k.factorial * d.choose k) := by rw [h2]
      _ = k.factorial * (3 ^ k * d.choose k) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hfac

/-- Kővári–Sós–Turán for `K_{10, 10}` in the unit-distance graph on `S ⊂ ℝ⁴`:
if `|S| ≥ 600000` and every `x ∈ S` has at least `|S| / 2` unit-distance neighbors in `S`,
then `S` contains disjoint 10-point subsets `A, B` with `dist a b = 1` for all `a ∈ A, b ∈ B`. -/
private lemma exists_K10_10_of_min_degree {S : Finset Pt4}
    (hS : 600000 ≤ S.card)
    (hdeg : ∀ x ∈ S, S.card / 2 ≤ (S.filter (fun y => dist x y = 1)).card) :
    ∃ (A B : Finset Pt4), A ⊆ S ∧ B ⊆ S ∧ A.card = 10 ∧ B.card = 10 ∧
      ∀ a ∈ A, ∀ b ∈ B, dist a b = 1 := by
  classical
  set n := S.card
  set d := n / 2
  by_contra hno
  push Not at hno
  -- For every 10-element subset T ⊆ S, count common unit-distance neighbors of T in S.
  let commonNbrs : Finset Pt4 → Finset Pt4 :=
    fun T => S.filter (fun x => ∀ y ∈ T, dist x y = 1)
  have hcommon_le : ∀ T ∈ S.powersetCard 10, (commonNbrs T).card ≤ 9 := by
    intro T hT
    by_contra hgt
    push Not at hgt
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hgt
    have hTsub : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
    have hTcard : T.card = 10 := (Finset.mem_powersetCard.mp hT).2
    have hAS : A ⊆ S := fun a ha => (Finset.mem_filter.mp (hAsub ha)).1
    obtain ⟨a, ha, b, hb, hne⟩ := hno A T hAS hTsub hAcard hTcard
    exact hne ((Finset.mem_filter.mp (hAsub ha)).2 b hb)
  -- Double-count pairs `(x, T)` with `x ∈ S`, `T ∈ S.powersetCard 10`, and `∀ y ∈ T, dist x y = 1`.
  have hdouble :
      ∑ x ∈ S, ((S.filter (fun y => dist x y = 1)).card).choose 10 =
      ∑ T ∈ S.powersetCard 10, (commonNbrs T).card := by
    have hLHS :
        ∑ x ∈ S, ((S.filter (fun y => dist x y = 1)).card).choose 10 =
        ∑ x ∈ S, ∑ T ∈ S.powersetCard 10, if ∀ y ∈ T, dist x y = 1 then 1 else 0 := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.card_powersetCard]
      rw [← Finset.card_filter]
      congr 1
      ext T
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
      constructor
      · rintro ⟨hsub, hcard⟩
        exact ⟨⟨fun y hy => (hsub hy).1, hcard⟩, fun y hy => (hsub hy).2⟩
      · rintro ⟨⟨hsub, hcard⟩, hdist⟩
        exact ⟨fun y hy => ⟨hsub hy, hdist y hy⟩, hcard⟩
    rw [hLHS, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    simp [commonNbrs, Finset.sum_boole]
  -- Lower bound LHS by `n * d.choose 10` and upper bound RHS by `9 * n.choose 10`.
  have hlower : n * d.choose 10 ≤ ∑ x ∈ S, ((S.filter (fun y => dist x y = 1)).card).choose 10 := by
    calc
      n * d.choose 10 = ∑ _x ∈ S, d.choose 10 := by simp [n]
      _ ≤ ∑ x ∈ S, ((S.filter (fun y => dist x y = 1)).card).choose 10 :=
        Finset.sum_le_sum (fun x hx => Nat.choose_le_choose 10 (hdeg x hx))
  have hupper : ∑ T ∈ S.powersetCard 10, (commonNbrs T).card ≤ 9 * n.choose 10 := by
    calc
      ∑ T ∈ S.powersetCard 10, (commonNbrs T).card
          ≤ ∑ _T ∈ S.powersetCard 10, 9 := Finset.sum_le_sum hcommon_le
      _ = 9 * n.choose 10 := by simp [n, Finset.card_powersetCard, mul_comm]
  have hineq : n * d.choose 10 ≤ 9 * n.choose 10 := hlower.trans (hdouble ▸ hupper)
  have hchoose : n.choose 10 ≤ 3 ^ 10 * d.choose 10 :=
    mul_choose_ge_choose (by omega) (by omega)
  have hd_pos : 0 < d.choose 10 := Nat.choose_pos (by omega)
  have hfinal : n * d.choose 10 ≤ (9 * 3 ^ 10) * d.choose 10 := by
    calc
      n * d.choose 10 ≤ 9 * n.choose 10 := hineq
      _ ≤ 9 * (3 ^ 10 * d.choose 10) := Nat.mul_le_mul_left 9 hchoose
      _ = (9 * 3 ^ 10) * d.choose 10 := by ring
  have hn_le : n ≤ 9 * 3 ^ 10 := Nat.le_of_mul_le_mul_right hfinal hd_pos
  -- `9 * 3 ^ 10 = 531441 < 600000 ≤ n`.
  omega

/-! ### Part 3: Unit-Distance Upper Bound in `ℝ⁴` -/

/-- Inductive core bound: `2 * dirUnitDistCount S ≤ n ^ 2 + 12 * n + 4 * K0` for all finite `S ⊂ ℝ⁴`. -/
private lemma two_mul_dirUnitDistCount_le_core (n : ℕ) :
    ∀ S : Finset Pt4, S.card = n → 2 * dirUnitDistCount S ≤ n ^ 2 + 12 * n + 4 * K0 := by
  classical
  induction n with
  | zero =>
    intro S hS
    rw [Finset.card_eq_zero.mp hS]
    simp [dirUnitDistCount]
  | succ m ih =>
    intro S hS
    by_cases hsmall : m + 1 ≤ 600000
    · -- Base range `n ≤ 600000`: trivial bound `dirUnitDistCount S ≤ n ^ 2 ≤ K0`.
      have htriv : dirUnitDistCount S ≤ (m + 1) ^ 2 := by
        unfold dirUnitDistCount
        calc
          ∑ x ∈ S, (S.filter (fun y => dist x y = 1)).card
              ≤ ∑ _x ∈ S, S.card :=
            Finset.sum_le_sum (fun x _ => Finset.card_filter_le S _)
          _ = (m + 1) ^ 2 := by simp [hS, sq]
      have hsq : (m + 1) ^ 2 ≤ K0 := by
        unfold K0
        exact Nat.pow_le_pow_left hsmall 2
      omega
    · -- Large case `m + 1 > 600000`: either some vertex has low degree, or all have high degree.
      by_cases hlow : ∃ v ∈ S, 2 * (S.filter (fun y => dist v y = 1)).card ≤ m + 5
      · rcases hlow with ⟨v, hvS, hvdeg⟩
        let S' := S.erase v
        have hS'card : S'.card = m := by
          rw [Finset.card_erase_of_mem hvS, hS]; omega
        have hih := ih S' hS'card
        -- Relate `dirUnitDistCount S` to `dirUnitDistCount S' + 2 * deg_S(v)`.
        have hsplit : dirUnitDistCount S ≤ dirUnitDistCount S' +
            2 * (S.filter (fun y => dist v y = 1)).card := by
          unfold dirUnitDistCount
          rw [← Finset.add_sum_erase S _ hvS]
          have htail :
              ∑ x ∈ S', (S.filter (fun y => dist x y = 1)).card ≤
              (∑ x ∈ S', (S'.filter (fun y => dist x y = 1)).card) +
              (S.filter (fun y => dist v y = 1)).card := by
            have hpoint : ∀ x ∈ S',
                (S.filter (fun y => dist x y = 1)).card =
                (S'.filter (fun y => dist x y = 1)).card +
                (if dist x v = 1 then 1 else 0) := by
              intro x _
              have hfilter :
                  S.filter (fun y => dist x y = 1) =
                  (S'.filter (fun y => dist x y = 1)) ∪
                  (if dist x v = 1 then ({v} : Finset Pt4) else ∅) := by
                ext y
                by_cases hdv : dist x v = 1
                · simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase,
                    Finset.mem_singleton, S', hdv, ↓reduceIte]
                  constructor
                  · rintro ⟨hyS, hdy⟩
                    by_cases hyv : y = v
                    · exact Or.inr hyv
                    · exact Or.inl ⟨⟨hyv, hyS⟩, hdy⟩
                  · rintro (⟨⟨_, hyS⟩, hdy⟩ | rfl)
                    · exact ⟨hyS, hdy⟩
                    · exact ⟨hvS, hdv⟩
                · simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase,
                    Finset.notMem_empty, or_false, S', hdv, ↓reduceIte]
                  constructor
                  · rintro ⟨hyS, hdy⟩
                    have hyv : y ≠ v := fun h => hdv (h ▸ hdy)
                    exact ⟨⟨hyv, hyS⟩, hdy⟩
                  · rintro ⟨⟨_, hyS⟩, hdy⟩
                    exact ⟨hyS, hdy⟩
              rw [hfilter, Finset.card_union_of_disjoint]
              · split_ifs <;> simp
              · split_ifs
                · rw [Finset.disjoint_singleton_right]
                  simp [S']
                · exact Finset.disjoint_empty_right _
            rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
            have hsum_v : ∑ x ∈ S', (if dist x v = 1 then 1 else 0) ≤
                (S.filter (fun y => dist v y = 1)).card := by
              rw [← Finset.card_filter]
              apply Finset.card_le_card
              intro x hx
              rw [Finset.mem_filter] at hx ⊢
              exact ⟨Finset.mem_of_mem_erase hx.1, by rw [dist_comm]; exact hx.2⟩
            omega
          change (S.filter (fun y => dist v y = 1)).card +
              ∑ x ∈ S', (S.filter (fun y => dist x y = 1)).card ≤
              (∑ x ∈ S', (S'.filter (fun y => dist x y = 1)).card) +
              2 * (S.filter (fun y => dist v y = 1)).card
          omega
        nlinarith
      · -- Every vertex has `2 * deg_S(v) ≥ m + 6 = n + 5`.
        exfalso
        push Not at hlow
        have hdeg_half : ∀ x ∈ S, S.card / 2 ≤ (S.filter (fun y => dist x y = 1)).card := by
          intro x hx
          have h := hlow x hx
          omega
        obtain ⟨A, B, hAS, hBS, hAcard, hBcard, hAB⟩ :=
          exists_K10_10_of_min_degree (by omega) hdeg_half
        obtain ⟨S₁, S₂, hS1S, hS2S, hdisj, hAS1, hBS2, hcap1, hcap2⟩ :=
          orthogonal_circle_partition hAS hBS (by omega) (by omega) hAB
        have hS1_ge : 10 ≤ S₁.card := hAcard ▸ Finset.card_le_card hAS1
        have hS2_ge : 10 ≤ S₂.card := hBcard ▸ Finset.card_le_card hBS2
        let T := S \ (S₁ ∪ S₂)
        have hcard_part : S₁.card + S₂.card + T.card = m + 1 := by
          have hun : S₁ ∪ S₂ ⊆ S := Finset.union_subset hS1S hS2S
          have hT : T.card = S.card - (S₁ ∪ S₂).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hun]
          have hU : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
          have hUle : (S₁ ∪ S₂).card ≤ S.card := Finset.card_le_card hun
          omega
        -- Double-count edges between S₁ and T: each `x ∈ T` has ≤ 2 neighbors in S₁.
        have hsum_S1_T :
            ∑ a ∈ S₁, (T.filter (fun x => dist a x = 1)).card ≤ 2 * T.card := by
          have hswap :
              ∑ a ∈ S₁, (T.filter (fun x => dist a x = 1)).card =
              ∑ x ∈ T, (S₁.filter (fun a => dist x a = 1)).card := by
            simp only [Finset.card_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun a _ => ?_))
            rw [dist_comm]
          rw [hswap]
          calc
            ∑ x ∈ T, (S₁.filter (fun a => dist x a = 1)).card
                ≤ ∑ _x ∈ T, 2 := by
              refine Finset.sum_le_sum (fun x hx => ?_)
              have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
              have hxnot : x ∉ S₁ ∪ S₂ := (Finset.mem_sdiff.mp hx).2
              exact hcap1 x hxS (fun h => hxnot (Finset.mem_union_right S₁ h))
            _ = 2 * T.card := by simp [mul_comm]
        -- Similarly between S₂ and T.
        have hsum_S2_T :
            ∑ b ∈ S₂, (T.filter (fun x => dist b x = 1)).card ≤ 2 * T.card := by
          have hswap :
              ∑ b ∈ S₂, (T.filter (fun x => dist b x = 1)).card =
              ∑ x ∈ T, (S₂.filter (fun b => dist x b = 1)).card := by
            simp only [Finset.card_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun b _ => ?_))
            rw [dist_comm]
          rw [hswap]
          calc
            ∑ x ∈ T, (S₂.filter (fun b => dist x b = 1)).card
                ≤ ∑ _x ∈ T, 2 := by
              refine Finset.sum_le_sum (fun x hx => ?_)
              have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
              have hxnot : x ∉ S₁ ∪ S₂ := (Finset.mem_sdiff.mp hx).2
              exact hcap2 x hxS (fun h => hxnot (Finset.mem_union_left S₂ h))
            _ = 2 * T.card := by simp [mul_comm]
        -- Pick `a ∈ S₁` minimizing `d_T(a)` and `b ∈ S₂` minimizing `d_T(b)`.
        have hS1_ne : S₁.Nonempty := Finset.card_pos.mp (by omega)
        have hS2_ne : S₂.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨a, haS1, ha_min⟩ :=
          Finset.exists_min_image S₁ (fun u => (T.filter (fun x => dist u x = 1)).card) hS1_ne
        obtain ⟨b, hbS2, hb_min⟩ :=
          Finset.exists_min_image S₂ (fun u => (T.filter (fun x => dist u x = 1)).card) hS2_ne
        have haT : 5 * (T.filter (fun x => dist a x = 1)).card ≤ T.card := by
          have h1 : S₁.card * (T.filter (fun x => dist a x = 1)).card ≤ 2 * T.card := by
            calc
              S₁.card * (T.filter (fun x => dist a x = 1)).card
                  = ∑ _u ∈ S₁, (T.filter (fun x => dist a x = 1)).card := by simp
              _ ≤ ∑ u ∈ S₁, (T.filter (fun x => dist u x = 1)).card :=
                Finset.sum_le_sum ha_min
              _ ≤ 2 * T.card := hsum_S1_T
          have h2 : 10 * (T.filter (fun x => dist a x = 1)).card ≤
              S₁.card * (T.filter (fun x => dist a x = 1)).card :=
            Nat.mul_le_mul_right _ hS1_ge
          omega
        have hbT : 5 * (T.filter (fun x => dist b x = 1)).card ≤ T.card := by
          have h1 : S₂.card * (T.filter (fun x => dist b x = 1)).card ≤ 2 * T.card := by
            calc
              S₂.card * (T.filter (fun x => dist b x = 1)).card
                  = ∑ _u ∈ S₂, (T.filter (fun x => dist b x = 1)).card := by simp
              _ ≤ ∑ u ∈ S₂, (T.filter (fun x => dist u x = 1)).card :=
                Finset.sum_le_sum hb_min
              _ ≤ 2 * T.card := hsum_S2_T
          have h2 : 10 * (T.filter (fun x => dist b x = 1)).card ≤
              S₂.card * (T.filter (fun x => dist b x = 1)).card :=
            Nat.mul_le_mul_right _ hS2_ge
          omega
        -- Upper-bound `deg_S(a)` and `deg_S(b)` by splitting `S = S₁ ∪ S₂ ∪ T`.
        have hS_eq : S = (S₁ ∪ S₂) ∪ T := by
          ext x
          simp only [T, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · intro hx
            by_cases h : x ∈ S₁ ∨ x ∈ S₂
            · exact Or.inl h
            · exact Or.inr ⟨hx, h⟩
          · rintro ((h1 | h2) | ⟨hx, _⟩)
            · exact hS1S h1
            · exact hS2S h2
            · exact hx
        have hdeg_split : ∀ u ∈ S,
            (S.filter (fun y => dist u y = 1)).card ≤
            (S₁.filter (fun y => dist u y = 1)).card +
            (S₂.filter (fun y => dist u y = 1)).card +
            (T.filter (fun y => dist u y = 1)).card := by
          intro u _
          conv_lhs => rw [hS_eq]
          rw [Finset.filter_union, Finset.filter_union]
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have ha_S1 : (S₁.filter (fun y => dist a y = 1)).card ≤ 2 :=
          hcap1 a (hS1S haS1) (Finset.disjoint_left.mp hdisj haS1)
        have hb_S2 : (S₂.filter (fun y => dist b y = 1)).card ≤ 2 :=
          hcap2 b (hS2S hbS2) (Finset.disjoint_right.mp hdisj hbS2)
        have ha_S2 : (S₂.filter (fun y => dist a y = 1)).card ≤ S₂.card := Finset.card_filter_le _ _
        have hb_S1 : (S₁.filter (fun y => dist b y = 1)).card ≤ S₁.card := Finset.card_filter_le _ _
        have hdega_le : (S.filter (fun y => dist a y = 1)).card ≤
            2 + S₂.card + (T.filter (fun y => dist a y = 1)).card :=
          (hdeg_split a (hS1S haS1)).trans (by omega)
        have hdegb_le : (S.filter (fun y => dist b y = 1)).card ≤
            S₁.card + 2 + (T.filter (fun y => dist b y = 1)).card :=
          (hdeg_split b (hS2S hbS2)).trans (by omega)
        have hdega_ge : m + 6 ≤ 2 * (S.filter (fun y => dist a y = 1)).card := hlow a (hS1S haS1)
        have hdegb_ge : m + 6 ≤ 2 * (S.filter (fun y => dist b y = 1)).card := hlow b (hS2S hbS2)
        omega

/-- **Unit-Distance Upper Bound in `ℝ⁴`:**
For every finite set `S ⊂ ℝ⁴`, the number of ordered unit-distance pairs satisfies
`2 * dirUnitDistCount S ≤ |S| ^ 2 + 2 * C1 * |S|`, i.e., `u(S) ≤ |S|² / 4 + (C1 / 2) * |S|`. -/
theorem unit_distance_R4_bound (S : Finset Pt4) :
    2 * dirUnitDistCount S ≤ S.card ^ 2 + 2 * C1 * S.card := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0]
    simp [dirUnitDistCount]
  · have hcore := two_mul_dirUnitDistCount_le_core S.card S rfl
    have hK : 4 * K0 ≤ 4 * K0 * S.card := Nat.le_mul_of_pos_right _ hpos
    unfold C1
    nlinarith

/-- Scaling invariance: for any `ρ > 0` and finite `S ⊂ ℝ⁴`,
`2 * |{(x, y) ∈ S × S : dist x y = ρ}| ≤ |S| ^ 2 + 2 * C1 * |S|`. -/
private lemma fixed_distance_R4_bound (S : Finset Pt4) {ρ : ℝ} (hρ : 0 < ρ) :
    2 * (∑ x ∈ S, (S.filter (fun y => dist x y = ρ)).card) ≤ S.card ^ 2 + 2 * C1 * S.card := by
  classical
  let f : Pt4 → Pt4 := fun x => ρ⁻¹ • x
  have hfinj : Function.Injective f := by
    intro x y hxy
    have h := congrArg (fun z : Pt4 => ρ • z) hxy
    simp only [f, smul_smul, mul_inv_cancel₀ (ne_of_gt hρ), one_smul] at h
    exact h
  let S' : Finset Pt4 := S.image f
  have hcard : S'.card = S.card := Finset.card_image_of_injective S hfinj
  have hdist : ∀ x y : Pt4, dist (f x) (f y) = 1 ↔ dist x y = ρ := by
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    dsimp only [f]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
    constructor
    · intro h
      have h' := congrArg (fun t => ρ * t) h
      simp only [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hρ), one_mul, mul_one] at h'
      exact h'
    · intro h
      rw [h, inv_mul_cancel₀ (ne_of_gt hρ)]
  have hsum : dirUnitDistCount S' = ∑ x ∈ S, (S.filter (fun y => dist x y = ρ)).card := by
    unfold dirUnitDistCount
    rw [Finset.sum_image (fun x _ y _ h => hfinj h)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hfilt : S'.filter (fun z => dist (f x) z = 1) =
        (S.filter (fun y => dist x y = ρ)).image f := by
      ext z
      simp only [S', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨y, hyS, rfl⟩, hd⟩
        exact ⟨y, ⟨hyS, (hdist x y).mp hd⟩, rfl⟩
      · rintro ⟨y, ⟨hyS, hd⟩, rfl⟩
        exact ⟨⟨y, hyS, rfl⟩, (hdist x y).mpr hd⟩
    rw [hfilt, Finset.card_image_of_injective _ hfinj]
  have hbound := unit_distance_R4_bound S'
  rw [hcard, hsum] at hbound
  exact hbound

/-! ### Part 4: Swanepoel's Theorem A and Erdős Problem #754 -/

/-- **Swanepoel (2013), Theorem A in `ℝ⁴` (exact integer form):**
For every finite set `S ⊂ ℝ⁴` and every assignment `r : Pt4 → ℝ` with `r x > 0` for all `x ∈ S`,
  `2 * favDistCount S r ≤ |S| ^ 2 + 2 * C1 * |S|`. -/
theorem swanepoel_theorem_A_R4_nat (S : Finset Pt4) (r : Pt4 → ℝ)
    (hr : ∀ x ∈ S, 0 < r x) :
    2 * favDistCount S r ≤ S.card ^ 2 + 2 * C1 * S.card := by
  classical
  let R : Finset ℝ := S.image r
  let fiber : ℝ → Finset Pt4 := fun ρ => S.filter (fun x => r x = ρ)
  have hdisj_fib : Set.PairwiseDisjoint (R : Set ℝ) fiber := by
    intro ρ₁ _ ρ₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hS_biUnion : S = R.biUnion fiber := by
    ext x
    simp only [R, fiber, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hx; exact ⟨r x, ⟨x, hx, rfl⟩, hx, rfl⟩
    · rintro ⟨_, _, hx, _⟩; exact hx
  have hcard_sum : S.card = ∑ ρ ∈ R, (fiber ρ).card := by
    conv_lhs => rw [hS_biUnion]
    exact Finset.card_biUnion hdisj_fib
  -- Decompose `favDistCount S r` by fibers `(ρ, ρ') ∈ R × R`.
  let cross : ℝ → ℝ → ℕ :=
    fun ρ₁ ρ₂ => ∑ x ∈ fiber ρ₁, ((fiber ρ₂).filter (fun y => dist x y = ρ₁)).card
  have hfav_decomp : favDistCount S r = ∑ ρ₁ ∈ R, ∑ ρ₂ ∈ R, cross ρ₁ ρ₂ := by
    unfold favDistCount
    have houter : ∑ x ∈ S, (S.filter (fun y => dist x y = r x)).card =
        ∑ ρ₁ ∈ R, ∑ x ∈ fiber ρ₁, (S.filter (fun y => dist x y = r x)).card := by
      conv_lhs => rw [hS_biUnion]
      rw [Finset.sum_biUnion hdisj_fib]
      refine Finset.sum_congr rfl (fun ρ₁ _ => Finset.sum_congr rfl (fun x _ => ?_))
      rw [← hS_biUnion]
    rw [houter]
    refine Finset.sum_congr rfl (fun ρ₁ _ => ?_)
    have hx_split : ∀ x ∈ fiber ρ₁,
        (S.filter (fun y => dist x y = r x)).card =
        ∑ ρ₂ ∈ R, ((fiber ρ₂).filter (fun y => dist x y = ρ₁)).card := by
      intro x hx
      have hrx : r x = ρ₁ := (Finset.mem_filter.mp hx).2
      rw [hrx]
      conv_lhs => rw [hS_biUnion]
      rw [Finset.filter_biUnion]
      refine Finset.card_biUnion ?_
      intro ρa hρa ρb hρb hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hdisj_fib hρa hρb hne)
    rw [Finset.sum_congr rfl hx_split, Finset.sum_comm]
  -- Between distinct fibers `ρ₁ ≠ ρ₂`, no pair `(x, y)` can realize both `ρ₁` and `ρ₂`.
  have hcross_off : ∀ ρ₁ ∈ R, ∀ ρ₂ ∈ R, ρ₁ ≠ ρ₂ →
      cross ρ₁ ρ₂ + cross ρ₂ ρ₁ ≤ (fiber ρ₁).card * (fiber ρ₂).card := by
    intro ρ₁ _ ρ₂ _ hne
    dsimp only [cross]
    have hswap :
        ∑ y ∈ fiber ρ₂, ((fiber ρ₁).filter (fun x => dist y x = ρ₂)).card =
        ∑ x ∈ fiber ρ₁, ((fiber ρ₂).filter (fun y => dist x y = ρ₂)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      rw [dist_comm]
    rw [hswap, ← Finset.sum_add_distrib]
    calc
      ∑ x ∈ fiber ρ₁,
          (((fiber ρ₂).filter (fun y => dist x y = ρ₁)).card +
           ((fiber ρ₂).filter (fun y => dist x y = ρ₂)).card)
          ≤ ∑ _x ∈ fiber ρ₁, (fiber ρ₂).card := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        have hdisj_xy : Disjoint ((fiber ρ₂).filter (fun y => dist x y = ρ₁))
            ((fiber ρ₂).filter (fun y => dist x y = ρ₂)) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact hne ((Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2)
        rw [← Finset.card_union_of_disjoint hdisj_xy]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      _ = (fiber ρ₁).card * (fiber ρ₂).card := by simp
  -- Inside each fiber `ρ ∈ R`, `2 * cross ρ ρ ≤ |fiber ρ|² + 2 * C1 * |fiber ρ|`.
  have hcross_diag : ∀ ρ ∈ R, 2 * cross ρ ρ ≤ (fiber ρ).card ^ 2 + 2 * C1 * (fiber ρ).card := by
    intro ρ hρ
    obtain ⟨x₀, hx₀S, rfl⟩ := Finset.mem_image.mp hρ
    exact fixed_distance_R4_bound (fiber (r x₀)) (hr x₀ hx₀S)
  -- Combine diagonal and off-diagonal terms.
  have hsum_all :
      2 * (∑ ρ₁ ∈ R, ∑ ρ₂ ∈ R, cross ρ₁ ρ₂) =
      ∑ ρ₁ ∈ R, ∑ ρ₂ ∈ R, (cross ρ₁ ρ₂ + cross ρ₂ ρ₁) := by
    have hcomm : ∑ ρ₁ ∈ R, ∑ ρ₂ ∈ R, cross ρ₂ ρ₁ = ∑ ρ₁ ∈ R, ∑ ρ₂ ∈ R, cross ρ₁ ρ₂ := by
      rw [Finset.sum_comm]
    calc
      2 * (∑ ρ₁ ∈ R, ∑ ρ₂ ∈ R, cross ρ₁ ρ₂)
          = (∑ ρ₁ ∈ R, ∑ ρ₂ ∈ R, cross ρ₁ ρ₂) + (∑ ρ₁ ∈ R, ∑ ρ₂ ∈ R, cross ρ₂ ρ₁) := by
        rw [hcomm, two_mul]
      _ = ∑ ρ₁ ∈ R, ((∑ ρ₂ ∈ R, cross ρ₁ ρ₂) + (∑ ρ₂ ∈ R, cross ρ₂ ρ₁)) :=
        (Finset.sum_add_distrib).symm
      _ = ∑ ρ₁ ∈ R, ∑ ρ₂ ∈ R, (cross ρ₁ ρ₂ + cross ρ₂ ρ₁) :=
        Finset.sum_congr rfl (fun _ _ => (Finset.sum_add_distrib).symm)
  rw [hfav_decomp, hsum_all]
  have hterm :
      ∑ ρ₁ ∈ R, ∑ ρ₂ ∈ R, (cross ρ₁ ρ₂ + cross ρ₂ ρ₁) ≤
      ∑ ρ₁ ∈ R, ∑ ρ₂ ∈ R,
        ((fiber ρ₁).card * (fiber ρ₂).card + if ρ₁ = ρ₂ then 2 * C1 * (fiber ρ₁).card else 0) := by
    refine Finset.sum_le_sum (fun ρ₁ hρ₁ => Finset.sum_le_sum (fun ρ₂ hρ₂ => ?_))
    by_cases heq : ρ₁ = ρ₂
    · subst heq
      simp only [↓reduceIte, ← two_mul, ← sq]
      exact hcross_diag ρ₁ hρ₁
    · simp only [heq, ↓reduceIte, add_zero]
      exact hcross_off ρ₁ hρ₁ ρ₂ hρ₂ heq
  have hRHS :
      ∑ ρ₁ ∈ R, ∑ ρ₂ ∈ R,
        ((fiber ρ₁).card * (fiber ρ₂).card + if ρ₁ = ρ₂ then 2 * C1 * (fiber ρ₁).card else 0) =
      S.card ^ 2 + 2 * C1 * S.card := by
    simp_rw [Finset.sum_add_distrib]
    have h1 : ∑ ρ₁ ∈ R, ∑ ρ₂ ∈ R, (fiber ρ₁).card * (fiber ρ₂).card = S.card ^ 2 := by
      rw [hcard_sum, sq, Finset.sum_mul_sum]
    have h2 : ∑ ρ₁ ∈ R, ∑ ρ₂ ∈ R, (if ρ₁ = ρ₂ then 2 * C1 * (fiber ρ₁).card else 0) =
        2 * C1 * S.card := by
      have hinner : ∀ ρ₁ ∈ R,
          ∑ ρ₂ ∈ R, (if ρ₁ = ρ₂ then 2 * C1 * (fiber ρ₁).card else 0) =
          2 * C1 * (fiber ρ₁).card := by
        intro ρ₁ hρ₁
        rw [Finset.sum_ite_eq R ρ₁]
        simp [hρ₁]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hcard_sum]
    rw [h1, h2]
  exact hterm.trans (le_of_eq hRHS)

/-- **Swanepoel (2013), Theorem A in `ℝ⁴`:**
There exists an absolute constant `C > 0` (explicitly `C = C1`) such that for every finite
set `S ⊂ ℝ⁴` of `n` points and every positive distance assignment `r : Pt4 → ℝ`,
  `∑ x ∈ S, |{y ∈ S : dist x y = r x}| ≤ (1 / 2) * n ^ 2 + C * n`. -/
theorem swanepoel_theorem_A_R4 :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Pt4) (r : Pt4 → ℝ),
      (∀ x ∈ S, 0 < r x) →
      (favDistCount S r : ℝ) ≤ (1 / 2 : ℝ) * (S.card : ℝ) ^ 2 + C * (S.card : ℝ) := by
  refine ⟨(C1 : ℝ), by unfold C1 K0; norm_num, fun S r hr => ?_⟩
  have hnat : (2 * favDistCount S r : ℝ) ≤ ((S.card ^ 2 + 2 * C1 * S.card : ℕ) : ℝ) := by
    exact_mod_cast swanepoel_theorem_A_R4_nat S r hr
  push_cast at hnat
  linarith

/-- **Erdős Problem #754 (JSP-000620, Avis–Erdős–Pach [AEP88], Swanepoel [Sw13]):**
There exists an absolute constant `C > 0` such that for every finite nonempty set `S ⊂ ℝ⁴`
and every `k : ℕ`, if every `x ∈ S` has at least `k` points in `S` equidistant from `x`
(at some positive distance `d(x) > 0`), then `k ≤ |S| / 2 + C`. -/
theorem erdos_754 :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Pt4) (k : ℕ), S.Nonempty →
      (∀ x ∈ S, ∃ d : ℝ, 0 < d ∧ k ≤ (S.filter (fun y => dist x y = d)).card) →
      (k : ℝ) ≤ (S.card : ℝ) / 2 + C := by
  classical
  obtain ⟨C, hCpos, hSwan⟩ := swanepoel_theorem_A_R4
  refine ⟨C, hCpos, fun S k hSne h => ?_⟩
  -- Choose a positive distance `r x` witnessing at least `k` equidistant points for each `x ∈ S`.
  let r : Pt4 → ℝ := fun x =>
    if hx : x ∈ S then Classical.choose (h x hx) else 1
  have hr_eq : ∀ x (hx : x ∈ S), r x = Classical.choose (h x hx) := by
    intro x hx
    dsimp only [r]
    simp [hx]
  have hr_pos : ∀ x ∈ S, 0 < r x := by
    intro x hx
    rw [hr_eq x hx]
    exact (Classical.choose_spec (h x hx)).1
  have hfav_ge : S.card * k ≤ favDistCount S r := by
    unfold favDistCount
    calc
      S.card * k = ∑ _x ∈ S, k := by simp
      _ ≤ ∑ x ∈ S, (S.filter (fun y => dist x y = r x)).card := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        have hspec := (Classical.choose_spec (h x hx)).2
        have hfeq : S.filter (fun y => dist x y = r x) =
            S.filter (fun y => dist x y = Classical.choose (h x hx)) := by
          ext y; simp [hr_eq x hx]
        rw [hfeq]
        exact hspec
  have hfav_le := hSwan S r hr_pos
  have hge_real : (S.card : ℝ) * (k : ℝ) ≤ (favDistCount S r : ℝ) := by
    exact_mod_cast hfav_ge
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hSne
  have hmul : (S.card : ℝ) * (k : ℝ) ≤ (S.card : ℝ) * ((S.card : ℝ) / 2 + C) := by
    nlinarith
  exact le_of_mul_le_mul_left hmul hSpos

end JSP000620
