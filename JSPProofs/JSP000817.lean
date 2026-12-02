import Mathlib

/-!
# JSP-000817 (Erdős Problem #984): Two-Coloring `ℕ` with `k ≪_ε a^ε` Monochromatic APs (Zach Hunter 2025)

Erdős (1980, p. 92, a question of Spencer) asked whether `ℕ` can be `2`-colored such that every
monochromatic `k`-term arithmetic progression `{a, a + d, …, a + (k - 1) d}` (`a, d ≥ 1`) satisfies
`k ≪_ε a^ε` for all `ε > 0`.

Zach Hunter (2025) resolved this affirmatively by combining:
1. Off-diagonal van der Waerden bounds `w(3, k) ≥ k^{c log k / log log k}` — equivalently, for all
   large `N`, a `2`-coloring of `[0, N)` with no `false` `3`-AP and no `true`
   `exp(C √(log N · log log N))`-AP (Hunter, *Improved lower bounds for van der Waerden numbers*,
   `arXiv:2111.01099`), and
2. An alternating dyadic-block coloring on `I_t = [100^t, 100^{t+1})` (reversing the two colors on
   even vs. odd blocks `t`) so that any long monochromatic AP must stay within at most `3`
   consecutive blocks and hence has length subpolynomial in its starting point `a`.

## Proof architecture (self-contained, complete, standard axioms only)

To avoid all continuous Haar-measure and Weyl-equidistribution machinery, we discretize Hunter's
`arXiv:2111.01099` torus construction onto the **finite prime torus `(ZMod P)^D`** for a
sufficiently large odd prime `P` (exists by `Nat.exists_infinite_primes`). On `(ZMod P)^D`:
- Every continuous integral `∫_{𝕋^D}` becomes an exact finite average `P^{-D} ∑_{x : (ZMod P)^D}`.
- Weyl equidistribution of `x ↦ (ξ₁ · x, …, ξ_m · x)` becomes exact `𝔽_P`-linear surjectivity
  with uniform fiber cardinality `P^{D - m}` whenever `P > m! · B^m`.
- The cutoff `χ` is an explicit finite trigonometric polynomial whose Fourier coefficients are
  natural numbers supported on `|ξ| ≤ k`, and Fourier inversion is an exact finite character sum.

Sections:
1. **Part 1:** Core definitions (`IsMonoAP`, `HasMonoAPIn`), finite torus `(ZMod P)^D` geometry
   (`balRep`, `torusNorm1`, `torusInfNorm`, `torusEuclidSq`, `torusDot`), and exact `𝔽_P`-linear
   fiber counting (`card_fiber_linearMap_of_linIndep`).
2. **Part 2:** Appendix A (`lattice_gen` — elementary Mahler short basis over `ℚ` via triangular
   reduction) and Appendix B (`con_w` discrete Fejér kernel and `con_chi` discrete trigonometric
   polynomial cutoff on `(ZMod P)^D`).
3. **Part 3:** Hunter's `arXiv:2111.01099` construction on `(ZMod P)^D` — Proposition 2.1
   (well-distributed centers), Section 3 (blue `3`-AP avoidance via parallelogram law), Section 4
   (Diophantine rotations `Θ`), Section 5 (red `X`-AP avoidance via Fourier positivity + random
   annulus radii), yielding `hunter_vdw_coloring`.
4. **Part 4:** Zach Hunter's alternating dyadic-block construction on `I_t = [100^t, 100^{t+1})`,
   proving `JSP000817.erdos_984`.
-/

namespace JSP000817

open scoped BigOperators Matrix
open Finset

/-! ### Core definitions -/

/-- A `k`-term arithmetic progression `{a, a + d, …, a + (k - 1) d}` is monochromatic under `col`. -/
def IsMonoAP (col : ℕ → Bool) (a d k : ℕ) : Prop :=
  ∀ i : ℕ, i < k → col (a + i * d) = col a

/-- `col` contains a monochromatic `k`-term AP of color `b` completely inside `[A, B)`. -/
def HasMonoAPIn (col : ℕ → Bool) (b : Bool) (A B k : ℕ) : Prop :=
  ∃ a d : ℕ, 1 ≤ d ∧ A ≤ a ∧ a + (k - 1) * d < B ∧ ∀ i : ℕ, i < k → col (a + i * d) = b

/-! ### Part 1: Finite Torus `(ZMod P)^D` Geometry & Exact `𝔽_P`-Linear Fiber Counting -/

/-- Balanced integer representative of `x : ZMod P` in `(-P/2, P/2]`. -/
def balRep (P : ℕ) (x : ZMod P) : ℤ :=
  if 2 * x.val ≤ P then (x.val : ℤ) else (x.val : ℤ) - (P : ℤ)

private lemma balRep_coe_eq {P : ℕ} [NeZero P] (x : ZMod P) : (balRep P x : ZMod P) = x := by
  dsimp [balRep]
  split_ifs <;> simp

private lemma balRep_abs_le {P : ℕ} [NeZero P] (x : ZMod P) :
    2 * |balRep P x| ≤ (P : ℤ) := by
  dsimp [balRep]
  have hx : x.val < P := x.val_lt
  split_ifs with h
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega
  · rw [abs_of_neg (by omega)]; omega

private lemma balRep_intCast {P : ℕ} [NeZero P] {z : ℤ} (hz : 2 * |z| < (P : ℤ)) :
    balRep P (z : ZMod P) = z := by
  have hmod : ((balRep P (z : ZMod P) - z : ℤ) : ZMod P) = 0 := by
    push_cast; rw [balRep_coe_eq, sub_self]
  have hdvd : (P : ℤ) ∣ (balRep P (z : ZMod P) - z) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp hmod
  obtain ⟨k, hk⟩ := hdvd
  have h1 : 2 * |balRep P (z : ZMod P)| ≤ (P : ℤ) := balRep_abs_le _
  have hlt : |balRep P (z : ZMod P) - z| < (P : ℤ) := by
    have htri : |balRep P (z : ZMod P) - z| ≤ |balRep P (z : ZMod P)| + |z| := abs_sub _ _
    omega
  rw [hk, abs_mul, abs_of_pos (Nat.cast_pos.mpr (NeZero.pos P))] at hlt
  have hk0 : k = 0 := by
    by_contra hne
    have h1k : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
    have hPpos : (0 : ℤ) < (P : ℤ) := Nat.cast_pos.mpr (NeZero.pos P)
    nlinarith
  rw [hk0, mul_zero] at hk
  omega

private lemma balRep_abs_le_of_int {P : ℕ} [NeZero P] (z : ℤ) :
    |balRep P (z : ZMod P)| ≤ |z| := by
  by_cases hz : 2 * |z| < (P : ℤ)
  · rw [balRep_intCast hz]
  · have h1 := balRep_abs_le (P := P) (z : ZMod P)
    omega

private lemma balRep_neg {P : ℕ} [NeZero P] (hodd : P % 2 = 1) (x : ZMod P) :
    balRep P (-x) = -balRep P x := by
  have h1 : 2 * |-balRep P x| < (P : ℤ) := by
    rw [abs_neg]
    have hle := balRep_abs_le (P := P) x
    omega
  have hcoe : ((-balRep P x : ℤ) : ZMod P) = -x := by
    push_cast; rw [balRep_coe_eq]
  rw [← hcoe]
  exact balRep_intCast h1

/-- Normalized `1`-dimensional torus norm `‖x‖_𝕋 = |balRep x| / P ∈ [0, 1/2]`. -/
noncomputable def torusNorm1 (P : ℕ) (x : ZMod P) : ℝ :=
  |(balRep P x : ℝ)| / (P : ℝ)

private lemma torusNorm1_nonneg (P : ℕ) (x : ZMod P) : 0 ≤ torusNorm1 P x := by
  dsimp [torusNorm1]; positivity

private lemma torusNorm1_le_half {P : ℕ} [NeZero P] (x : ZMod P) : torusNorm1 P x ≤ 1 / 2 := by
  dsimp [torusNorm1]
  have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  rw [div_le_div_iff₀ hP (by norm_num)]
  have h := balRep_abs_le (P := P) x
  have hR : (2 : ℝ) * |(balRep P x : ℝ)| ≤ (P : ℝ) := by exact_mod_cast h
  linarith

private lemma torusNorm1_zero (P : ℕ) [NeZero P] : torusNorm1 P 0 = 0 := by
  dsimp [torusNorm1, balRep]; simp

private lemma torusNorm1_neg {P : ℕ} [NeZero P] (hodd : P % 2 = 1) (x : ZMod P) :
    torusNorm1 P (-x) = torusNorm1 P x := by
  dsimp [torusNorm1]
  rw [balRep_neg hodd, Int.cast_neg, abs_neg]

private lemma torusNorm1_le_of_int {P : ℕ} [NeZero P] (z : ℤ) :
    torusNorm1 P (z : ZMod P) ≤ |(z : ℝ)| / (P : ℝ) := by
  dsimp [torusNorm1]
  have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hP)
  have h := balRep_abs_le_of_int (P := P) z
  exact_mod_cast h

private lemma torusNorm1_add_le {P : ℕ} [NeZero P] (x y : ZMod P) :
    torusNorm1 P (x + y) ≤ torusNorm1 P x + torusNorm1 P y := by
  have heq : x + y = ((balRep P x + balRep P y : ℤ) : ZMod P) := by
    push_cast; rw [balRep_coe_eq, balRep_coe_eq]
  rw [heq]
  have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  calc torusNorm1 P ((balRep P x + balRep P y : ℤ) : ZMod P)
      ≤ |((balRep P x + balRep P y : ℤ) : ℝ)| / (P : ℝ) := torusNorm1_le_of_int _
    _ = |(balRep P x : ℝ) + (balRep P y : ℝ)| / (P : ℝ) := by push_cast; rfl
    _ ≤ (|(balRep P x : ℝ)| + |(balRep P y : ℝ)|) / (P : ℝ) :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (le_of_lt hP)
    _ = torusNorm1 P x + torusNorm1 P y := by dsimp [torusNorm1]; ring

private lemma torusNorm1_int_mul_le {P : ℕ} [NeZero P] (n : ℤ) (x : ZMod P) :
    torusNorm1 P ((n : ZMod P) * x) ≤ |(n : ℝ)| * torusNorm1 P x := by
  have heq : (n : ZMod P) * x = ((n * balRep P x : ℤ) : ZMod P) := by
    push_cast; rw [balRep_coe_eq]
  rw [heq]
  calc torusNorm1 P ((n * balRep P x : ℤ) : ZMod P)
      ≤ |((n * balRep P x : ℤ) : ℝ)| / (P : ℝ) := torusNorm1_le_of_int _
    _ = |(n : ℝ)| * |(balRep P x : ℝ)| / (P : ℝ) := by rw [Int.cast_mul, abs_mul]
    _ = |(n : ℝ)| * torusNorm1 P x := by dsimp [torusNorm1]; ring

/-- Normalized `D`-dimensional torus `ℓ^∞` norm `‖x‖_{𝕋^D} = max_i ‖x_i‖_𝕋`. -/
noncomputable def torusInfNorm {D : ℕ} (P : ℕ) (x : Fin D → ZMod P) : ℝ :=
  if h : 0 < D then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun i => torusNorm1 P (x i))
  else 0

private lemma torusNorm1_le_torusInfNorm {D : ℕ} {P : ℕ} (x : Fin D → ZMod P) (i : Fin D) :
    torusNorm1 P (x i) ≤ torusInfNorm P x := by
  have hD : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [torusInfNorm, hD, ↓reduceDIte]
  exact Finset.le_sup' (fun j => torusNorm1 P (x j)) (Finset.mem_univ i)

private lemma torusInfNorm_le_iff {D : ℕ} {P : ℕ} (hD : 0 < D) (x : Fin D → ZMod P) {r : ℝ} :
    torusInfNorm P x ≤ r ↔ ∀ i : Fin D, torusNorm1 P (x i) ≤ r := by
  simp only [torusInfNorm, hD, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left]

private lemma torusInfNorm_lt_iff {D : ℕ} {P : ℕ} (hD : 0 < D) (x : Fin D → ZMod P) {r : ℝ} :
    torusInfNorm P x < r ↔ ∀ i : Fin D, torusNorm1 P (x i) < r := by
  simp only [torusInfNorm, hD, ↓reduceDIte, Finset.sup'_lt_iff, Finset.mem_univ, forall_true_left]

/-- Squared Euclidean norm on `(ZMod P)^D`: `∑_i (balRep(x_i) / P)^2`. -/
noncomputable def torusEuclidSq {D : ℕ} (P : ℕ) (x : Fin D → ZMod P) : ℝ :=
  ∑ i : Fin D, (torusNorm1 P (x i)) ^ 2

/-- Balanced real lift `balVec x : Fin D → ℝ` with coordinates in `(-1/2, 1/2]`. -/
noncomputable def balVec {D : ℕ} (P : ℕ) (x : Fin D → ZMod P) : Fin D → ℝ :=
  fun i => (balRep P (x i) : ℝ) / (P : ℝ)

private lemma torusEuclidSq_eq_sum_balVec_sq {D : ℕ} (P : ℕ) (x : Fin D → ZMod P) :
    torusEuclidSq P x = ∑ i : Fin D, (balVec P x i) ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [torusNorm1, balVec]
  rw [div_pow, sq_abs, div_pow]

private lemma balVec_add_of_small {D : ℕ} {P : ℕ} [NeZero P] {x y : Fin D → ZMod P}
    (hxy : ∀ i : Fin D, torusNorm1 P (x i) + torusNorm1 P (y i) < 1 / 2) :
    ∀ i : Fin D, balVec P (x + y) i = balVec P x i + balVec P y i := by
  intro i
  dsimp [balVec]
  have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hsum_lt : 2 * |balRep P (x i) + balRep P (y i)| < (P : ℤ) := by
    have h1 := hxy i
    dsimp [torusNorm1] at h1
    have h2 : (|(balRep P (x i) : ℝ)| + |(balRep P (y i) : ℝ)|) / (P : ℝ) < 1 / 2 := by
      rw [add_div]; exact h1
    have h3 : 2 * (|(balRep P (x i) : ℝ)| + |(balRep P (y i) : ℝ)|) < (P : ℝ) := by
      have := (div_lt_div_iff₀ hP (by norm_num : (0 : ℝ) < 2)).mp h2
      linarith
    have h4 : |(balRep P (x i) : ℝ) + (balRep P (y i) : ℝ)| ≤
        |(balRep P (x i) : ℝ)| + |(balRep P (y i) : ℝ)| := abs_add_le _ _
    have h5 : 2 * |((balRep P (x i) + balRep P (y i) : ℤ) : ℝ)| < (P : ℝ) := by
      push_cast; linarith
    exact_mod_cast h5
  have heq : x i + y i = ((balRep P (x i) + balRep P (y i) : ℤ) : ZMod P) := by
    push_cast; rw [balRep_coe_eq, balRep_coe_eq]
  change (balRep P (x i + y i) : ℝ) / (P : ℝ) = _
  rw [heq, balRep_intCast hsum_lt, Int.cast_add, add_div]

/-- Integer dot product `ξ · x` in `ZMod P`. -/
def torusDot {D : ℕ} {P : ℕ} (ξ : Fin D → ℤ) (x : Fin D → ZMod P) : ZMod P :=
  ∑ i : Fin D, (ξ i : ZMod P) * x i

private lemma torusDot_add_right {D P : ℕ} (ξ : Fin D → ℤ) (x y : Fin D → ZMod P) :
    torusDot ξ (x + y) = torusDot ξ x + torusDot ξ y := by
  dsimp [torusDot]; simp [mul_add, Finset.sum_add_distrib]

private lemma torusDot_sub_right {D P : ℕ} (ξ : Fin D → ℤ) (x y : Fin D → ZMod P) :
    torusDot ξ (x - y) = torusDot ξ x - torusDot ξ y := by
  dsimp [torusDot]; simp [mul_sub, Finset.sum_sub_distrib]

private lemma torusDot_smul_right {D P : ℕ} (ξ : Fin D → ℤ) (c : ZMod P) (x : Fin D → ZMod P) :
    torusDot ξ (c • x) = c * torusDot ξ x := by
  dsimp [torusDot]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma torusDot_add_left {D P : ℕ} (ξ η : Fin D → ℤ) (x : Fin D → ZMod P) :
    torusDot (ξ + η) x = torusDot ξ x + torusDot η x := by
  dsimp [torusDot]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_add, add_mul]

private lemma torusDot_int_smul_left {D P : ℕ} (c : ℤ) (ξ : Fin D → ℤ) (x : Fin D → ZMod P) :
    torusDot (c • ξ) x = (c : ZMod P) * torusDot ξ x := by
  dsimp [torusDot]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul]; ring

private lemma torusDot_zero_left {D P : ℕ} (x : Fin D → ZMod P) :
    torusDot (0 : Fin D → ℤ) x = 0 := by
  simp [torusDot]

/-- Invertible `m × m` minor extraction for `m` linearly independent integer vectors in `ℚ^D`. -/
private lemma exists_nonzero_minor_of_linIndep {D m : ℕ} (ξ : Fin m → Fin D → ℤ)
    (hli : LinearIndependent ℚ (fun i : Fin m => fun j : Fin D => (ξ i j : ℚ))) :
    ∃ cols : Fin m ↪ Fin D, (Matrix.of (fun i j : Fin m => ξ i (cols j))).det ≠ 0 := by
  -- View `ξ` as a linear map `L : (Fin D → ℚ) →ₗ[ℚ] (Fin m → ℚ)` with rows `ξ i`.
  -- Actually its transpose `T : (Fin m → ℚ) →ₗ[ℚ] (Fin D → ℚ)` is injective (`hli`),
  -- so the columns `c_j : Fin m → ℚ := fun i => ξ i j` span `Fin m → ℚ`!
  let colVec : Fin D → (Fin m → ℚ) := fun j i => (ξ i j : ℚ)
  have hspan : Submodule.span ℚ (Set.range colVec) = ⊤ := by
    by_contra hnot
    let S := Submodule.span ℚ (Set.range colVec)
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl S
    have hQ_ne : Q ≠ ⊥ := by
      intro hbot
      have : S = ⊤ := by rw [← hQ.sup_eq_top, hbot, sup_bot_eq]
      exact hnot this
    obtain ⟨q₀, hq₀_mem, hq₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ_ne
    let πQ : (Fin m → ℚ) →ₗ[ℚ] Q := Q.projectionOnto S hQ.symm
    let f : (Fin m → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun u => ∑ i : Fin m, (πQ u : Fin m → ℚ) i * q₀ i
        map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c u => by simp [Finset.mul_sum, mul_assoc] }
    have hf_span : ∀ u ∈ S, f u = 0 := by
      intro u hu
      have h0 : πQ u = 0 := Submodule.projectionOnto_apply_right hQ.symm ⟨u, hu⟩
      simp [f, h0]
    have hf_q₀ : f q₀ ≠ 0 := by
      have hq : πQ q₀ = ⟨q₀, hq₀_mem⟩ := Submodule.projectionOnto_apply_left hQ.symm ⟨q₀, hq₀_mem⟩
      change ∑ i : Fin m, (πQ q₀ : Fin m → ℚ) i * q₀ i ≠ 0
      rw [hq]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, q₀ i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hq₀_ne (funext hall)
      have hpos : 0 < ∑ i : Fin m, q₀ i * q₀ i := by
        refine lt_of_lt_of_le (mul_self_pos.mpr hi₀) ?_
        exact Finset.single_le_sum (fun i _ => mul_self_nonneg (q₀ i)) (Finset.mem_univ i₀)
      exact ne_of_gt hpos
    let a : Fin m → ℚ := fun i => f (Pi.single i 1)
    have ha_ne : a ≠ 0 := by
      intro ha0
      apply hf_q₀
      have hq : q₀ = ∑ i : Fin m, q₀ i • Pi.single i (1 : ℚ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hq, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      have : f (Pi.single i 1) = 0 := congrFun ha0 i
      rw [this, mul_zero]
    have hdep : ∑ i : Fin m, a i • (fun j : Fin D => (ξ i j : ℚ)) = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hfj : f (colVec j) = 0 := hf_span (colVec j) (Submodule.subset_span ⟨j, rfl⟩)
      have hcol_eq : colVec j = ∑ i : Fin m, (ξ i j : ℚ) • Pi.single i (1 : ℚ) := by
        ext i; simp [colVec, Finset.sum_apply, Pi.single_apply]
      rw [hcol_eq, map_sum] at hfj
      simpa [a, mul_comm] using hfj
    have hall0 := (Fintype.linearIndependent_iff.mp hli) a hdep
    exact ha_ne (funext hall0)
  -- Extract a basis of `Fin m → ℚ` from `Set.range colVec`!
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent ℚ (Set.range colVec)
  have hI_top : Submodule.span ℚ (Set.range (Subtype.val : I → Fin m → ℚ)) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact hI_span.trans hspan
  have hI_fin : I.Finite := (Set.finite_range colVec).subset hI_sub
  let _ : Fintype I := hI_fin.fintype
  let b := Module.Basis.mk hI_li (le_of_eq hI_top.symm)
  have hcard : Fintype.card I = m := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin m ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  let cols0 : Fin m → Fin D := fun j => Classical.choose (hI_sub (e j).property)
  have hcols0_spec : ∀ j : Fin m, colVec (cols0 j) = (e j).val :=
    fun j => Classical.choose_spec (hI_sub (e j).property)
  have hcols0_inj : Function.Injective cols0 := by
    intro j₁ j₂ h
    have h1 : (e j₁).val = (e j₂).val := by rw [← hcols0_spec j₁, ← hcols0_spec j₂, h]
    exact e.injective (Subtype.ext h1)
  let cols : Fin m ↪ Fin D := ⟨cols0, hcols0_inj⟩
  refine ⟨cols, ?_⟩
  let M : Matrix (Fin m) (Fin m) ℤ := Matrix.of (fun i j => ξ i (cols j))
  let MQ : Matrix (Fin m) (Fin m) ℚ := M.map (Int.castRingHom ℚ)
  have hdet_cast : (M.det : ℚ) = MQ.det := RingHom.map_det (Int.castRingHom ℚ) M
  intro hdet0
  have hMQ0 : MQ.det = 0 := by rw [← hdet_cast, hdet0, Int.cast_zero]
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMQ0
  have hlin : ∑ j : Fin m, v j • (e j).val = 0 := by
    ext i
    have hi := congrFun hv_mul i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hi
    rw [← hcols0_spec j]
    change v j * (ξ i (cols0 j) : ℚ) = (ξ i (cols0 j) : ℚ) * v j
    ring
  have hli_e : LinearIndependent ℚ (fun j : Fin m => (e j).val) := hI_li.comp e e.injective
  have hv0 := (Fintype.linearIndependent_iff.mp hli_e) v hlin
  exact hv_ne (funext hv0)

private lemma int_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℤ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfg a (Finset.mem_insert_self a s)
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hps (hfa.trans hga)

/-- Determinant bound for an `m × m` integer matrix with entries bounded by `B`. -/
private lemma abs_det_le_factorial_mul_pow {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (B : ℕ)
    (hM : ∀ i j, |M i j| ≤ (B : ℤ)) :
    |M.det| ≤ (m.factorial : ℤ) * (B : ℤ) ^ m := by
  rw [Matrix.det_apply]
  have htri : |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i| ≤
      ∑ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      |Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i| ≤ (B : ℤ) ^ m := by
    intro σ
    have hsign_abs : |Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i| = |∏ i : Fin m, M (σ i) i| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign_abs, Finset.abs_prod]
    calc ∏ i : Fin m, |M (σ i) i|
        ≤ ∏ _i : Fin m, (B : ℤ) :=
          int_prod_le_prod Finset.univ _ _ (fun _ _ => abs_nonneg _) (fun i _ => hM (σ i) i)
      _ = (B : ℤ) ^ m := by simp
  calc |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i|
      ≤ ∑ _σ : Equiv.Perm (Fin m), (B : ℤ) ^ m := htri.trans (Finset.sum_le_sum fun σ _ => hterm σ)
    _ = (Fintype.card (Equiv.Perm (Fin m)) : ℤ) * (B : ℤ) ^ m := by simp
    _ = (m.factorial : ℤ) * (B : ℤ) ^ m := by simp [Fintype.card_perm]

/-- Exact `𝔽_P`-linear fiber counting on `(ZMod P)^D` replacing Weyl equidistribution!
For `m` `ℚ`-linearly independent integer vectors `ξ₁, …, ξ_m ∈ ℤ^D` with `|ξ_i| ≤ B` and any
prime `P > m! * B^m`, the linear map `φ(x) = (ξ₁ · x, …, ξ_m · x)` from `(ZMod P)^D` to `(ZMod P)^m`
is surjective and every fiber `φ⁻¹(y)` has exact cardinality `P^{D - m}`! -/
private lemma card_fiber_linearMap_of_linIndep {D m B P : ℕ} [Fact (Nat.Prime P)]
    (ξ : Fin m → Fin D → ℤ)
    (hli : LinearIndependent ℚ (fun i : Fin m => fun j : Fin D => (ξ i j : ℚ)))
    (hB : ∀ i j, |ξ i j| ≤ (B : ℤ))
    (hP : m.factorial * B ^ m < P) :
    let φ : (Fin D → ZMod P) →ₗ[ZMod P] (Fin m → ZMod P) :=
      { toFun := fun x i => torusDot (ξ i) x
        map_add' := fun x y => by ext i; exact torusDot_add_right (ξ i) x y
        map_smul' := fun c x => by ext i; exact torusDot_smul_right (ξ i) c x }
    Function.Surjective φ ∧
    ∀ y : Fin m → ZMod P, ((Finset.univ : Finset (Fin D → ZMod P)).filter (fun x => φ x = y)).card =
      P ^ (D - m) := by
  intro φ
  obtain ⟨cols, hdet_ne⟩ := exists_nonzero_minor_of_linIndep ξ hli
  have hmD : m ≤ D := by
    have := Fintype.card_le_of_injective cols cols.injective
    simpa using this
  let M : Matrix (Fin m) (Fin m) ℤ := Matrix.of (fun i j => ξ i (cols j))
  have hdet_le : |M.det| ≤ (m.factorial : ℤ) * (B : ℤ) ^ m :=
    abs_det_le_factorial_mul_pow M B (fun i j => hB i (cols j))
  have hdet_lt_P : |M.det| < (P : ℤ) := by
    have hP_int : (m.factorial : ℤ) * (B : ℤ) ^ m < (P : ℤ) := by exact_mod_cast hP
    omega
  let MP : Matrix (Fin m) (Fin m) (ZMod P) := M.map (Int.castRingHom (ZMod P))
  have hMP_det_ne : MP.det ≠ 0 := by
    have hcast : MP.det = (M.det : ZMod P) := (RingHom.map_det (Int.castRingHom (ZMod P)) M).symm
    rw [hcast]
    intro h0
    have hdvd : (P : ℤ) ∣ M.det := (ZMod.intCast_zmod_eq_zero_iff_dvd M.det P).mp h0
    obtain ⟨k, hk⟩ := hdvd
    have hk_ne : k ≠ 0 := fun h => hdet_ne (by rw [hk, h, mul_zero])
    have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
    have hP_pos : (0 : ℤ) < (P : ℤ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime P).pos
    have : (P : ℤ) ≤ |M.det| := by
      rw [hk, abs_mul, abs_of_pos hP_pos]; nlinarith
    omega
  have hMP_unit : IsUnit MP.det := isUnit_iff_ne_zero.mpr hMP_det_ne
  -- Explicit right-inverse `s : (Fin m → ZMod P) → (Fin D → ZMod P)` with `φ (s y) = y`!
  classical
  let s : (Fin m → ZMod P) → (Fin D → ZMod P) := fun y d =>
    if h : ∃ j : Fin m, cols j = d then (MP⁻¹.mulVec y) (Classical.choose h) else 0
  have hs_spec : ∀ y : Fin m → ZMod P, φ (s y) = y := by
    intro y
    let v : Fin m → ZMod P := MP⁻¹.mulVec y
    ext i
    change ∑ d : Fin D, (ξ i d : ZMod P) * s y d = y i
    have hsum_eq : ∑ d : Fin D, (ξ i d : ZMod P) * s y d =
        ∑ j : Fin m, (ξ i (cols j) : ZMod P) * v j := by
      have hsub : ∑ d : Fin D, (ξ i d : ZMod P) * s y d =
          ∑ d ∈ (Finset.univ : Finset (Fin m)).image cols, (ξ i d : ZMod P) * s y d := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun d _ hd => ?_).symm
        have hnot : ¬ ∃ j : Fin m, cols j = d := by
          rintro ⟨j, rfl⟩; exact hd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
        simp [s, hnot]
      rw [hsub, Finset.sum_image (fun a _ b _ h => cols.injective h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hex : ∃ k : Fin m, cols k = cols j := ⟨j, rfl⟩
      have hch : Classical.choose hex = j := cols.injective (Classical.choose_spec hex)
      simp only [s, dite_eq_left, hex, hch, v]
    rw [hsum_eq]
    have hmul : (MP * MP⁻¹).mulVec y = y := by
      rw [Matrix.mul_nonsing_inv MP hMP_unit, Matrix.one_mulVec]
    have hi := congrFun hmul i
    rw [← Matrix.mulVec_mulVec] at hi
    simpa [Matrix.mulVec, dotProduct, MP, M, v] using hi
  have hsurj : Function.Surjective φ := fun y => ⟨s y, hs_spec y⟩
  refine ⟨hsurj, fun y => ?_⟩
  -- Explicit bijection `(Fin D → ZMod P) ≃ (Fin m → ZMod P) × {k | φ k = 0}`!
  let KerSet := (Finset.univ : Finset (Fin D → ZMod P)).filter (fun k => φ k = 0)
  have hker_card : KerSet.card = P ^ (D - m) := by
    have hprod_eq : (Finset.univ : Finset (Fin D → ZMod P)).card =
        ((Finset.univ : Finset (Fin m → ZMod P)) ×ˢ KerSet).card := by
      refine Finset.card_bij (fun x _ => (φ x, x - s (φ x))) ?_ ?_ ?_
      · intro x _
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [map_sub, hs_spec]; ext i; exact sub_self _
      · intro x₁ _ x₂ _ heq
        have h1 : φ x₁ = φ x₂ := congrArg Prod.fst heq
        have h2 : x₁ - s (φ x₁) = x₂ - s (φ x₂) := congrArg Prod.snd heq
        rw [h1] at h2
        exact sub_left_inj.mp h2
      · intro ⟨y', k⟩ hyk
        rw [Finset.mem_product, Finset.mem_filter] at hyk
        refine ⟨s y' + k, Finset.mem_univ _, ?_⟩
        have hphi : φ (s y' + k) = y' := by rw [map_add, hs_spec, hyk.2.2, add_zero]
        ext i
        · exact congrFun hphi i
        · rw [hphi]; change s y' i + k i - s y' i = k i; ring
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, Fintype.card_fin] at hprod_eq
    have hpow : P ^ D = P ^ m * P ^ (D - m) := by rw [← pow_add, Nat.add_sub_of_le hmD]
    have hPm_pos : 0 < P ^ m := pow_pos (Fact.out : Nat.Prime P).pos m
    exact Nat.eq_of_mul_eq_mul_left hPm_pos (by linarith)
  have hbij : ((Finset.univ : Finset (Fin D → ZMod P)).filter (fun x => φ x = y)).card =
      KerSet.card := by
    refine Finset.card_bij (fun x _ => x - s y) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [map_sub, hx.2, hs_spec]; ext i; exact sub_self _⟩
    · intro a _ b _ heq; exact sub_left_inj.mp heq
    · intro k hk
      rw [Finset.mem_filter] at hk
      refine ⟨k + s y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right k (s y)⟩
      rw [map_add, hk.2, zero_add, hs_spec]
  rw [hbij, hker_card]

/-! ### Part 2A: Appendix A — Elementary Mahler Short Basis (`lattice_gen`) -/

/-- **Appendix A (`lattice_gen`, Hunter `arXiv:2111.01099` Lemma A.2 / Green Lemma A.2)**:
Given `m` linearly independent integer vectors `v₁, …, v_m ∈ ℤ^D` with `|v_i| ≤ Q` (`Q ≥ 1`),
there exist `m` linearly independent vectors `w₁, …, w_m ∈ (span_ℚ v) ∩ ℤ^D` with `|w_i| ≤ m * Q`
such that EVERY `x ∈ (span_ℚ v) ∩ ℤ^D` with `|x| ≤ Q` is a `ℤ`-linear combination
`x = ∑ i, n_i • w_i` with `|n_i| ≤ m! * (m * Q)^m`.

Proved completely elementarily over `ℚ` via triangular `ℤ`-basis construction (Cassels Section V.4
Lemma 8) + Cramer's rule on an invertible `m × m` minor, with zero external lattice-theory imports. -/
private lemma lattice_gen {D m Q : ℕ} (hQ : 1 ≤ Q) (v : Fin m → Fin D → ℤ)
    (hli : LinearIndependent ℚ (fun i : Fin m => fun j : Fin D => (v i j : ℚ)))
    (hv : ∀ i j, |v i j| ≤ (Q : ℤ)) :
    ∃ w : Fin m → Fin D → ℤ,
      LinearIndependent ℚ (fun i : Fin m => fun j : Fin D => (w i j : ℚ)) ∧
      (∀ i, ∃ c : Fin m → ℚ, ∀ j, (w i j : ℚ) = ∑ k : Fin m, c k * (v k j : ℚ)) ∧
      (∀ i j, |w i j| ≤ (m : ℤ) * (Q : ℤ)) ∧
      (∀ x : Fin D → ℤ,
        (∃ c : Fin m → ℚ, ∀ j, (x j : ℚ) = ∑ k : Fin m, c k * (v k j : ℚ)) →
        (∀ j, |x j| ≤ (Q : ℤ)) →
        ∃ n : Fin m → ℤ,
          (∀ j, x j = ∑ i : Fin m, n i * w i j) ∧
          (∀ i, |n i| ≤ (m.factorial : ℤ) * ((m : ℤ) * (Q : ℤ)) ^ m)) := by
  -- Step 1: Extract an invertible `m × m` minor of `v` with nonzero integer determinant `Δ`!
  obtain ⟨cols, hdet_ne⟩ := exists_nonzero_minor_of_linIndep v hli
  let M : Matrix (Fin m) (Fin m) ℤ := Matrix.of (fun i j => v i (cols j))
  let Δ : ℕ := M.det.natAbs
  have hΔ_pos : 0 < Δ := Int.natAbs_pos.mpr hdet_ne
  -- Key denominator property: for ANY `x ∈ (span_ℚ v) ∩ ℤ^D` with `x = ∑ c_k v_k`,
  -- `M.det * c_k ∈ ℤ` (and hence `(Δ : ℚ) * c_k ∈ ℤ`)!
  have hdenom : ∀ (x : Fin D → ℤ) (c : Fin m → ℚ),
      (∀ j, (x j : ℚ) = ∑ k : Fin m, c k * (v k j : ℚ)) →
      ∀ k : Fin m, ∃ z : ℤ, (Δ : ℚ) * c k = (z : ℚ) := by
    intro x c hc k
    -- Note `x(cols j) = ∑_k c_k * M k j`, i.e., `Mᵀ.mulVec c = x ∘ cols`!
    -- Multiply by `Mᵀ.adjugate`: `M.det • c = Mᵀ.adjugate.mulVec (x ∘ cols)`!
    let MT : Matrix (Fin m) (Fin m) ℤ := Mᵀ
    let xcol : Fin m → ℤ := fun j => x (cols j)
    let zvec : Fin m → ℤ := MT.adjugate.mulVec xcol
    have hmulQ : ∀ j : Fin m, (MT.map (Int.castRingHom ℚ)).mulVec c j = (xcol j : ℚ) := by
      intro j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, MT, Matrix.transpose_apply, M,
        Matrix.of_apply, eq_intCast, xcol]
      rw [hc (cols j)]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hadj : (M.det : ℚ) • c = fun i => (zvec i : ℚ) := by
      have h1 : (MT.adjugate.map (Int.castRingHom ℚ) * MT.map (Int.castRingHom ℚ)).mulVec c =
          (MT.adjugate.map (Int.castRingHom ℚ)).mulVec (fun j => (xcol j : ℚ)) := by
        rw [← Matrix.mulVec_mulVec]
        congr 1; ext j; exact hmulQ j
      have h2 : MT.adjugate * MT = MT.det • (1 : Matrix (Fin m) (Fin m) ℤ) :=
        Matrix.adjugate_mul MT
      have h3 : MT.adjugate.map (Int.castRingHom ℚ) * MT.map (Int.castRingHom ℚ) =
          (M.det : ℚ) • (1 : Matrix (Fin m) (Fin m) ℚ) := by
        rw [← Matrix.map_mul, h2, Matrix.det_transpose]
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          eq_intCast, mul_ite, mul_one, mul_zero]
        split_ifs <;> simp
      rw [h3, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      rw [h1]
      ext i
      simp only [zvec, Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast]
      push_cast; rfl
    have hk := congrFun hadj k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    rcases Int.natAbs_eq M.det with hpos | hneg
    · refine ⟨zvec k, ?_⟩
      have hcast : (M.det : ℚ) = (Δ : ℚ) := by
        have : M.det = (Δ : ℤ) := hpos
        exact_mod_cast this
      rw [← hcast, hk]
    · refine ⟨-zvec k, ?_⟩
      have hcast : (M.det : ℚ) = -(Δ : ℚ) := by
        have : M.det = -(Δ : ℤ) := by omega
        exact_mod_cast this
      rw [hcast] at hk
      push_cast; linarith
  -- Step 2: By induction on `r ≤ m`, construct upper-triangular `ℤ`-basis `w_0, …, w_{r-1}`
  -- generating `Λ_r := {x ∈ ℤ^D : x ∈ span_ℚ {v_0, …, v_{r-1}}}` over `ℤ`, with coefficients
  -- `w_i = ∑_{t ≤ i} C_{i,t} v_t` satisfying `0 < C_{i,i} ≤ 1` and `0 ≤ C_{i,t} < 1` for `t < i`!
  have hind : ∀ (r : ℕ) (hr : r ≤ m),
      ∃ (W : Fin r → Fin D → ℤ) (C : Fin r → Fin m → ℚ),
        (∀ i : Fin r, ∀ j : Fin D, (W i j : ℚ) = ∑ t : Fin m, C i t * (v t j : ℚ)) ∧
        (∀ i : Fin r, ∀ t : Fin m, i.val < t.val → C i t = 0) ∧
        (∀ i : Fin r, 0 < C i ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ ∧
          C i ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ ≤ 1) ∧
        (∀ i : Fin r, ∀ t : Fin m, 0 ≤ C i t ∧ C i t ≤ 1) ∧
        (∀ x : Fin D → ℤ, ∀ c : Fin m → ℚ,
          (∀ j, (x j : ℚ) = ∑ t : Fin m, c t * (v t j : ℚ)) →
          (∀ t : Fin m, r ≤ t.val → c t = 0) →
          ∃ n : Fin r → ℤ, ∀ j, x j = ∑ i : Fin r, n i * W i j) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun x c hc hc0 => ⟨Fin.elim0, fun j => ?_⟩⟩
      have hxj : (x j : ℚ) = 0 := by
        rw [hc j]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [hc0 t (Nat.zero_le _), zero_mul]
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact_mod_cast hxj
    | succ r ih =>
      obtain ⟨W_p, C_p, hWp_eq, hWp_tri, hWp_diag, hWp_bnd, hWp_gen⟩ := ih (Nat.le_of_succ_le hr)
      let rFin : Fin m := ⟨r, hr⟩
      -- Look at positive integers `d` such that `∃ x ∈ ℤ^D, x = ∑_{t ≤ r} c_t v_t` with `c_r = d / Δ`!
      let P_pos (d : ℕ) : Prop :=
        0 < d ∧ ∃ (x : Fin D → ℤ) (c : Fin m → ℚ),
          (∀ j, (x j : ℚ) = ∑ t : Fin m, c t * (v t j : ℚ)) ∧
          (∀ t : Fin m, r < t.val → c t = 0) ∧
          c rFin = (d : ℚ) / (Δ : ℚ)
      have hex_Δ : P_pos Δ := by
        refine ⟨hΔ_pos, v rFin, fun t => if t = rFin then 1 else 0, ?_, ?_, ?_⟩
        · intro j; simp
        · intro t ht; simp [show t ≠ rFin by intro h; subst h; exact lt_irrefl _ ht]
        · simp only [↓reduceIte]
          exact (div_self (Nat.cast_ne_zero.mpr (ne_of_gt hΔ_pos) : (Δ : ℚ) ≠ 0)).symm
      classical
      let d₀ := Nat.find (⟨Δ, hex_Δ⟩ : ∃ d, P_pos d)
      have hd₀_spec : P_pos d₀ := Nat.find_spec (⟨Δ, hex_Δ⟩ : ∃ d, P_pos d)
      have hd₀_min : ∀ d < d₀, ¬ P_pos d := fun d hd => Nat.find_min (⟨Δ, hex_Δ⟩ : ∃ d, P_pos d) hd
      have hd₀_le_Δ : d₀ ≤ Δ := Nat.find_min' (⟨Δ, hex_Δ⟩ : ∃ d, P_pos d) hex_Δ
      obtain ⟨hd₀_pos, u₀, c₀, hu₀_eq, hu₀_tri, hu₀_diag⟩ := hd₀_spec
      -- Reverse-reduce `u₀` against `W_p (r-1), …, W_p 0` so all coefficients `t < r` lie in `[0, 1)`!
      have hred : ∀ s : ℕ, s ≤ r →
          ∃ (u : Fin D → ℤ) (cu : Fin m → ℚ),
            (∀ j, (u j : ℚ) = ∑ t : Fin m, cu t * (v t j : ℚ)) ∧
            (∀ t : Fin m, r < t.val → cu t = 0) ∧
            cu rFin = (d₀ : ℚ) / (Δ : ℚ) ∧
            (∀ t : Fin m, r - s ≤ t.val → t.val < r → 0 ≤ cu t ∧ cu t < 1) := by
        intro s hs
        induction s with
        | zero =>
          refine ⟨u₀, c₀, hu₀_eq, hu₀_tri, hu₀_diag, fun t h1 h2 => by omega⟩
        | succ s ihs =>
          obtain ⟨u, cu, hu_eq, hu_tri, hu_diag, hu_bnd⟩ := ihs (Nat.le_of_succ_le hs)
          let idx : Fin r := ⟨r - (s + 1), by omega⟩
          let idxM : Fin m := ⟨r - (s + 1), by omega⟩
          have hdiag_pos : 0 < C_p idx idxM := (hWp_diag idx).1
          have hdiag_le1 : C_p idx idxM ≤ 1 := (hWp_diag idx).2
          let q : ℤ := Int.floor (cu idxM / C_p idx idxM)
          let u' : Fin D → ℤ := fun j => u j - q * W_p idx j
          let cu' : Fin m → ℚ := fun t => cu t - (q : ℚ) * C_p idx t
          refine ⟨u', cu', ?_, ?_, ?_, ?_⟩
          · intro j
            dsimp [u', cu']
            push_cast
            rw [hu_eq j, hWp_eq idx j, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun t _ => by ring
          · intro t ht
            dsimp [cu']
            rw [hu_tri t ht, hWp_tri idx t (by dsimp [idx]; omega), mul_zero, sub_zero]
          · dsimp [cu']
            rw [hu_diag, hWp_tri idx rFin (by dsimp [idx, rFin]; omega), mul_zero, sub_zero]
          · intro t ht1 ht2
            by_cases hteq : t.val = r - (s + 1)
            · have ht_eq : t = idxM := Fin.ext hteq
              rw [ht_eq]
              dsimp [cu']
              have hfl1 : (q : ℚ) ≤ cu idxM / C_p idx idxM := Int.floor_le _
              have hfl2 : cu idxM / C_p idx idxM < (q : ℚ) + 1 := Int.lt_floor_add_one _
              have h1 : (q : ℚ) * C_p idx idxM ≤ cu idxM := (le_div_iff₀ hdiag_pos).mp hfl1
              have h2 : cu idxM < ((q : ℚ) + 1) * C_p idx idxM := (div_lt_iff₀ hdiag_pos).mp hfl2
              constructor <;> linarith
            · dsimp [cu']
              have hgt : idx.val < t.val := by dsimp [idx]; omega
              rw [hWp_tri idx t hgt, mul_zero, sub_zero]
              exact hu_bnd t (by omega) ht2
      obtain ⟨w_new, c_new, hw_eq, hw_tri, hw_diag, hw_bnd⟩ := hred r (le_refl r)
      -- Assemble `W_new : Fin (r + 1) → Fin D → ℤ` and `C_new : Fin (r + 1) → Fin m → ℚ`!
      let W_new : Fin (r + 1) → Fin D → ℤ := fun i =>
        if h : i.val < r then W_p ⟨i.val, h⟩ else w_new
      let C_new : Fin (r + 1) → Fin m → ℚ := fun i =>
        if h : i.val < r then C_p ⟨i.val, h⟩ else c_new
      refine ⟨W_new, C_new, ?_, ?_, ?_, ?_, ?_⟩
      · intro i j
        dsimp [W_new, C_new]
        split_ifs with h
        · exact hWp_eq ⟨i.val, h⟩ j
        · exact hw_eq j
      · intro i t ht
        dsimp [C_new]
        split_ifs with h
        · exact hWp_tri ⟨i.val, h⟩ t ht
        · have hir : i.val = r := by omega
          exact hw_tri t (by omega)
      · intro i
        dsimp [C_new]
        split_ifs with h
        · exact hWp_diag ⟨i.val, h⟩
        · have hir : i.val = r := by omega
          have heq_f : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩ : Fin m) = rFin := Fin.ext hir
          rw [heq_f, hw_diag]
          constructor
          · exact div_pos (Nat.cast_pos.mpr hd₀_pos) (Nat.cast_pos.mpr hΔ_pos)
          · exact (div_le_one (Nat.cast_pos.mpr hΔ_pos)).mpr (by exact_mod_cast hd₀_le_Δ)
      · intro i t
        dsimp [C_new]
        split_ifs with h
        · exact hWp_bnd ⟨i.val, h⟩ t
        · by_cases ht1 : t.val < r
          · have hb := hw_bnd t (by omega) ht1
            exact ⟨hb.1, le_of_lt hb.2⟩
          · by_cases ht2 : t.val = r
            · have ht_eq : t = rFin := Fin.ext ht2
              rw [ht_eq, hw_diag]
              exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
                (div_le_one (Nat.cast_pos.mpr hΔ_pos)).mpr (by exact_mod_cast hd₀_le_Δ)⟩
            · rw [hw_tri t (by omega)]
              exact ⟨le_refl 0, by norm_num⟩
      · -- Generation property: every `x ∈ Λ_{r+1}` is a `ℤ`-linear combination of `W_new`!
        intro x c hx hc_tri
        obtain ⟨z, hz⟩ := hdenom x c hx rFin
        -- Divide `z` by `d₀` with remainder `rem = z % d₀ ∈ [0, d₀)`!
        let q : ℤ := z / (d₀ : ℤ)
        let rem : ℤ := z % (d₀ : ℤ)
        have hrem_nn : 0 ≤ rem := Int.emod_nonneg z (Int.natCast_ne_zero.mpr (ne_of_gt hd₀_pos))
        have hrem_lt : rem < (d₀ : ℤ) := Int.emod_lt_of_pos z (Nat.cast_pos.mpr hd₀_pos)
        let x' : Fin D → ℤ := fun j => x j - q * w_new j
        let c' : Fin m → ℚ := fun t => c t - (q : ℚ) * c_new t
        have hx'_eq : ∀ j, (x' j : ℚ) = ∑ t : Fin m, c' t * (v t j : ℚ) := by
          intro j; dsimp [x', c']; push_cast
          rw [hx j, hw_eq j, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
        have hc'_tri : ∀ t : Fin m, r < t.val → c' t = 0 := by
          intro t ht; dsimp [c']
          rw [hc_tri t (by omega), hw_tri t ht, mul_zero, sub_zero]
        have hc'_r : c' rFin = (rem : ℚ) / (Δ : ℚ) := by
          dsimp [c']; rw [hw_diag]
          have hdiv : z = (d₀ : ℤ) * q + rem := by
            dsimp [q, rem]
            have := Int.mul_ediv_add_emod z (d₀ : ℤ)
            linarith
          have hdivQ : (z : ℚ) = (d₀ : ℚ) * (q : ℚ) + (rem : ℚ) := by exact_mod_cast hdiv
          have hΔ_ne : (Δ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hΔ_pos)
          have hcr : c rFin = (z : ℚ) / (Δ : ℚ) := by
            rw [← hz]; field_simp
          rw [hcr, hdivQ]; field_simp; ring
        have hrem0 : rem = 0 := by
          by_contra hne
          have hrem_pos : 0 < rem.toNat := by omega
          have hrem_lt_d₀ : rem.toNat < d₀ := by omega
          have hrem_cast : (rem.toNat : ℚ) = (rem : ℚ) := by
            have : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
            exact_mod_cast this
          exact hd₀_min rem.toNat hrem_lt_d₀
            ⟨hrem_pos, x', c', hx'_eq, hc'_tri, by rw [hc'_r, hrem_cast]⟩
        have hc'_tri_r : ∀ t : Fin m, r ≤ t.val → c' t = 0 := by
          intro t ht
          by_cases hteq : t.val = r
          · rw [show t = rFin from Fin.ext hteq, hc'_r, hrem0, Int.cast_zero, zero_div]
          · exact hc'_tri t (by omega)
        obtain ⟨n_p, hn_p⟩ := hWp_gen x' c' hx'_eq hc'_tri_r
        let n_new : Fin (r + 1) → ℤ := fun i =>
          if h : i.val < r then n_p ⟨i.val, h⟩ else q
        refine ⟨n_new, fun j => ?_⟩
        rw [Fin.sum_univ_castSucc]
        have hlast : n_new (Fin.last r) * W_new (Fin.last r) j = q * w_new j := by
          simp [n_new, W_new]
        have hinit : ∑ i : Fin r, n_new i.castSucc * W_new i.castSucc j =
            ∑ i : Fin r, n_p i * W_p i j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [n_new, W_new, i.isLt]
        rw [hlast, hinit, ← hn_p j]
        dsimp [x']; ring
  -- Apply `hind m (le_refl m)`!
  obtain ⟨w, C, hw_eq, hw_tri, hw_diag, hw_bnd, hw_gen⟩ := hind m (le_refl m)
  -- Check `w` is linearly independent over `ℚ` (upper-triangular with strictly positive diagonal)!
  have hw_li : LinearIndependent ℚ (fun i : Fin m => fun j : Fin D => (w i j : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    -- By reverse induction on `k`, prove `a i = 0` for all `i` with `m - k ≤ i.val`!
    have hrev : ∀ k : ℕ, ∀ i : Fin m, m - k ≤ i.val → a i = 0 := by
      intro k
      induction k with
      | zero => intro i hi; omega
      | succ k ihk =>
        intro i hi
        by_cases hgt : m - k ≤ i.val
        · exact ihk i hgt
        · have hi_eq : i.val = m - (k + 1) := by omega
          -- Expand `∑_l a_l • w_l = ∑_t (∑_l a_l * C l t) • v_t = 0`!
          have hcomb : ∑ t : Fin m, (∑ l : Fin m, a l * C l t) • (fun j : Fin D => (v t j : ℚ)) = 0 := by
            ext j
            have hj := congrFun ha j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
            calc ∑ t : Fin m, (∑ l : Fin m, a l * C l t) * (v t j : ℚ)
                = ∑ l : Fin m, a l * ∑ t : Fin m, C l t * (v t j : ℚ) := by
                  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                  exact Finset.sum_comm
              _ = ∑ l : Fin m, a l * (w l j : ℚ) := Finset.sum_congr rfl fun l _ => by rw [hw_eq l j]
              _ = 0 := hj
          have hcoeff0 := (Fintype.linearIndependent_iff.mp hli) _ hcomb i
          -- In `∑_l a_l * C l i`: for `l < i`, `C l i = 0` (`hw_tri`); for `l > i`, `a l = 0` (`ihk`)!
          have hsingle : ∑ l : Fin m, a l * C l i = a i * C i i := by
            rw [Finset.sum_eq_single i]
            · intro l _ hne
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
              · rw [hw_tri l i hlt, mul_zero]
              · rw [ihk l (by omega), zero_mul]
            · intro hi_not; exact absurd (Finset.mem_univ i) hi_not
          rw [hsingle] at hcoeff0
          have hdiag_ne : C i i ≠ 0 := ne_of_gt (hw_diag i).1
          exact (mul_eq_zero.mp hcoeff0).resolve_right hdiag_ne
    intro i; exact hrev m i (by omega)
  -- Check `|w i j| ≤ m * Q`!
  have hw_size : ∀ i j, |w i j| ≤ (m : ℤ) * (Q : ℤ) := by
    intro i j
    have hQ_bound : |(w i j : ℚ)| ≤ ((m : ℤ) * (Q : ℤ) : ℚ) := by
      rw [hw_eq i j]
      calc |∑ t : Fin m, C i t * (v t j : ℚ)|
          ≤ ∑ t : Fin m, |C i t * (v t j : ℚ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t : Fin m, (Q : ℚ) := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [abs_mul, abs_of_nonneg (hw_bnd i t).1]
            have hvt : |(v t j : ℚ)| ≤ (Q : ℚ) := by exact_mod_cast hv t j
            calc C i t * |(v t j : ℚ)| ≤ 1 * (Q : ℚ) :=
                  mul_le_mul (hw_bnd i t).2 hvt (abs_nonneg _) (by norm_num)
              _ = (Q : ℚ) := one_mul _
        _ = ((m : ℤ) * (Q : ℤ) : ℚ) := by simp
    exact_mod_cast hQ_bound
  -- Check Cramer's rule bound on `n i` for any `x ∈ (span_ℚ v) ∩ ℤ^D` with `|x j| ≤ Q`!
  obtain ⟨wcols, hwdet_ne⟩ := exists_nonzero_minor_of_linIndep w hw_li
  let MW : Matrix (Fin m) (Fin m) ℤ := Matrix.of (fun i j => w i (wcols j))
  refine ⟨w, hw_li, fun i => ⟨C i, hw_eq i⟩, hw_size, fun x ⟨cx, hcx⟩ hxQ => ?_⟩
  obtain ⟨n, hn⟩ := hw_gen x cx hcx (fun t ht => absurd t.isLt (not_lt.mpr ht))
  refine ⟨n, hn, fun i => ?_⟩
  -- `MWᵀ.mulVec n = x ∘ wcols` ⇒ `MW.det • n = MWᵀ.adjugate.mulVec (x ∘ wcols)`!
  -- Every entry of `MWᵀ.adjugate` is a cofactor (an `(m-1)×(m-1)` minor of `MW`), bounded by `(m-1)! (m Q)^{m-1}`!
  have hMWT_mul : MWᵀ.mulVec n = fun j => x (wcols j) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, MW, Matrix.of_apply]
    rw [hn (wcols j)]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hadj_mul : MW.det • n = MWᵀ.adjugate.mulVec (fun j => x (wcols j)) := by
    rw [← hMWT_mul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  -- Bound each entry of `MWᵀ.adjugate`: `|(MWᵀ.adjugate) i j| ≤ (m - 1)! * (m Q)^{m - 1}`!
  have hadj_entry : ∀ a b : Fin m, |MWᵀ.adjugate a b| ≤ ((m - 1).factorial : ℤ) * ((m : ℤ) * (Q : ℤ)) ^ (m - 1) := by
    intro a b
    -- Use `Matrix.adjugate_apply`: `adjugate A a b = det (A.updateRow b (Pi.single a 1))`!
    rw [Matrix.adjugate_apply]
    -- Actually `det (updateRow A b (Pi.single a 1))`: expand via `Matrix.det_apply`!
    -- Only permutations `σ` with `σ a = b` survive (all other terms have `0` in column `a` of row `b`? Wait: row `b` has `1` only at col `a`, so `σ` must map `a ↦ b`, leaving `(m - 1)!` permutations, each product having `1` at `a` and `m - 1` entries `≤ m * Q`!)!
    rw [Matrix.det_apply]
    have hsum_filt : ∑ σ : Equiv.Perm (Fin m),
        Equiv.Perm.sign σ • ∏ k : Fin m, (MWᵀ.updateRow b (Pi.single a 1)) (σ k) k =
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => σ a = b),
          Equiv.Perm.sign σ • ∏ k : Fin m, (MWᵀ.updateRow b (Pi.single a 1)) (σ k) k := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hσ => ?_).symm
      have hne : σ a ≠ b := by
        simpa [Finset.mem_filter] using hσ
      have hzero : ∏ k : Fin m, (MWᵀ.updateRow b (Pi.single a 1)) (σ k) k = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ b)) ?_
        have hσb : σ (σ⁻¹ b) = b := by simp
        rw [hσb, Matrix.updateRow_self]
        have hne' : σ⁻¹ b ≠ a := fun h => hne (by rw [← h, hσb])
        exact Pi.single_eq_of_ne hne' _
      simp [hzero]
    rw [hsum_filt]
    have htri := Finset.abs_sum_le_sum_abs
      (fun σ : Equiv.Perm (Fin m) => Equiv.Perm.sign σ • ∏ k : Fin m, (MWᵀ.updateRow b (Pi.single a 1)) (σ k) k)
      ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => σ a = b))
    have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => σ a = b),
        |Equiv.Perm.sign σ • ∏ k : Fin m, (MWᵀ.updateRow b (Pi.single a 1)) (σ k) k| ≤
          ((m : ℤ) * (Q : ℤ)) ^ (m - 1) := by
      intro σ hσ
      have hσab : σ a = b := (Finset.mem_filter.mp hσ).2
      have hsign_abs : |Equiv.Perm.sign σ • ∏ k : Fin m, (MWᵀ.updateRow b (Pi.single a 1)) (σ k) k| =
          |∏ k : Fin m, (MWᵀ.updateRow b (Pi.single a 1)) (σ k) k| := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign_abs, Finset.abs_prod]
      have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
        (fun k => |(MWᵀ.updateRow b (Pi.single a 1)) (σ k) k|) (Finset.mem_univ a)
      rw [← hsplit, hσab, Matrix.updateRow_self, Pi.single_eq_same, abs_one, one_mul]
      have hcard_er : (Finset.univ.erase a).card = m - 1 := by simp
      calc ∏ k ∈ Finset.univ.erase a, |(MWᵀ.updateRow b (Pi.single a 1)) (σ k) k|
          ≤ ∏ _k ∈ Finset.univ.erase a, ((m : ℤ) * (Q : ℤ)) := by
            refine int_prod_le_prod (Finset.univ.erase a) _ _ (fun _ _ => abs_nonneg _) fun k hk => ?_
            have hka : k ≠ a := (Finset.mem_erase.mp hk).1
            have hσkb : σ k ≠ b := fun h => hka (σ.injective (h.trans hσab.symm))
            rw [Matrix.updateRow_ne hσkb]
            exact hw_size k (wcols (σ k))
        _ = ((m : ℤ) * (Q : ℤ)) ^ (m - 1) := by rw [Finset.prod_const, hcard_er]
    have hcard_stab : ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => σ a = b)).card =
        (m - 1).factorial := by
      have h1 : ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => σ a = b)).card =
          ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => σ a = a)).card := by
        refine Finset.card_bij (fun σ _ => Equiv.swap a b * σ) ?_ ?_ ?_
        · intro σ hσ
          rw [Finset.mem_filter] at hσ ⊢
          exact ⟨Finset.mem_univ _, by simp [hσ.2]⟩
        · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
        · intro τ hτ
          rw [Finset.mem_filter] at hτ
          refine ⟨Equiv.swap a b * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hτ.2]⟩, by simp⟩
      rw [h1]
      have h2 : ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => σ a = a)).card =
          Fintype.card (Equiv.Perm {k : Fin m // k ≠ a}) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun σ hσ => Equiv.Perm.subtypePerm σ (fun x => by
            have ha := (Finset.mem_filter.mp hσ).2
            exact ⟨fun hx h => hx (by rw [h, ha]),
              fun hx h => hx (σ.injective (h.trans ha.symm))⟩))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro σ₁ hσ₁ σ₂ hσ₂ heq
          ext x
          by_cases hxa : x = a
          · rw [hxa, (Finset.mem_filter.mp hσ₁).2, (Finset.mem_filter.mp hσ₂).2]
          · have hsub := congrArg Subtype.val (Equiv.Perm.congr_fun heq ⟨x, hxa⟩)
            exact congrArg Fin.val hsub
        · intro τ _
          refine ⟨Equiv.Perm.ofSubtype τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp [Equiv.Perm.ofSubtype_apply_of_not_mem]⟩, ?_⟩
          ext ⟨x, hx⟩
          simp
      rw [h2, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    calc |∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => σ a = b),
            Equiv.Perm.sign σ • ∏ k : Fin m, (MWᵀ.updateRow b (Pi.single a 1)) (σ k) k|
        ≤ ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => σ a = b),
            ((m : ℤ) * (Q : ℤ)) ^ (m - 1) := htri.trans (Finset.sum_le_sum hterm)
      _ = ((m - 1).factorial : ℤ) * ((m : ℤ) * (Q : ℤ)) ^ (m - 1) := by
          rw [Finset.sum_const, hcard_stab, nsmul_eq_mul]
  -- Now finish `|n i| ≤ |MW.det * n i| ≤ m * (m-1)! (m Q)^{m-1} * Q ≤ m! * (m Q)^m`!
  have hdet1 : (1 : ℤ) ≤ |MW.det| := Int.one_le_abs hwdet_ne
  have hni_le : |n i| ≤ |MW.det * n i| := by
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) hdet1
  have hi_eq : MW.det * n i = ∑ j : Fin m, MWᵀ.adjugate i j * x (wcols j) := by
    have := congrFun hadj_mul i
    simpa [Matrix.mulVec, dotProduct] using this
  have hm_pos : 1 ≤ m := by have := i.isLt; omega
  calc |n i|
      ≤ |∑ j : Fin m, MWᵀ.adjugate i j * x (wcols j)| := hi_eq ▸ hni_le
    _ ≤ ∑ j : Fin m, |MWᵀ.adjugate i j * x (wcols j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, (((m - 1).factorial : ℤ) * ((m : ℤ) * (Q : ℤ)) ^ (m - 1) * (Q : ℤ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hadj_entry i j) (hxQ (wcols j)) (abs_nonneg _) (by positivity)
    _ = (m : ℤ) * (((m - 1).factorial : ℤ) * ((m : ℤ) * (Q : ℤ)) ^ (m - 1) * (Q : ℤ)) := by simp
    _ = (m.factorial : ℤ) * ((m : ℤ) * (Q : ℤ)) ^ (m - 1) * (Q : ℤ) := by
        have hfac : (m : ℤ) * ((m - 1).factorial : ℤ) = (m.factorial : ℤ) := by
          exact_mod_cast Nat.mul_factorial_pred (by omega : m ≠ 0)
        rw [← hfac]; ring
    _ ≤ (m.factorial : ℤ) * ((m : ℤ) * (Q : ℤ)) ^ (m - 1) * ((m : ℤ) * (Q : ℤ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_pos
        nlinarith
    _ = (m.factorial : ℤ) * ((m : ℤ) * (Q : ℤ)) ^ m := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm_pos]

/-! ### Part 2B: Appendix B — Discrete Characters, Fejér Kernel `con_w`, and Cutoff `con_chi` -/

/-- Additive character `e_P(t) = exp(2πi t / P)` on `ZMod P`. -/
noncomputable def eP (P : ℕ) (t : ZMod P) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / (P : ℂ))

private lemma eP_intCast {P : ℕ} [NeZero P] (z : ℤ) :
    eP P (z : ZMod P) = Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (P : ℂ)) := by
  dsimp [eP]
  have hdvd : (P : ℤ) ∣ (((z : ZMod P).val : ℤ) - z) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp (by push_cast; simp)
  obtain ⟨k, hk⟩ := hdvd
  have hP_ne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have hdiff : (2 * Real.pi * Complex.I * ((z : ZMod P).val : ℂ) / (P : ℂ)) =
      (2 * Real.pi * Complex.I * (z : ℂ) / (P : ℂ)) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have hkC : (((z : ZMod P).val : ℕ) : ℂ) = (z : ℂ) + (P : ℂ) * (k : ℂ) := by
      have : (((z : ZMod P).val : ℤ)) = z + (P : ℤ) * k := by omega
      exact_mod_cast this
    rw [hkC]; field_simp
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma eP_zero {P : ℕ} [NeZero P] : eP P 0 = 1 := by
  rw [← Int.cast_zero, eP_intCast]; simp

private lemma eP_add {P : ℕ} [NeZero P] (a b : ZMod P) :
    eP P (a + b) = eP P a * eP P b := by
  have ha : (balRep P a : ZMod P) = a := balRep_coe_eq a
  have hb : (balRep P b : ZMod P) = b := balRep_coe_eq b
  rw [← ha, ← hb, ← Int.cast_add, eP_intCast, eP_intCast, eP_intCast, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma eP_norm {P : ℕ} [NeZero P] (a : ZMod P) : ‖eP P a‖ = 1 := by
  dsimp [eP]
  have heq : (2 * Real.pi * Complex.I * (a.val : ℂ) / (P : ℂ)) =
      ((2 * Real.pi * (a.val : ℝ) / (P : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma eP_neg {P : ℕ} [NeZero P] (a : ZMod P) : eP P (-a) = (starRingEnd ℂ) (eP P a) := by
  have h1 : eP P a * eP P (-a) = 1 := by rw [← eP_add, add_neg_cancel, eP_zero]
  have h2 : eP P a * (starRingEnd ℂ) (eP P a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, eP_norm, one_pow, Complex.ofReal_one]
  have hne : eP P a ≠ 0 := by intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma eP_re_balRep {P : ℕ} [NeZero P] (a : ZMod P) :
    (eP P a).re = Real.cos (2 * Real.pi * (balRep P a : ℝ) / (P : ℝ)) := by
  conv_lhs => rw [← balRep_coe_eq a]
  rw [eP_intCast]
  have heq : (2 * Real.pi * Complex.I * (balRep P a : ℂ) / (P : ℂ)) =
      ((2 * Real.pi * (balRep P a : ℝ) / (P : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I_re]

private lemma sum_eP_mul {P : ℕ} [Fact (Nat.Prime P)] (a : ZMod P) :
    ∑ x : ZMod P, eP P (a * x) = if a = 0 then (P : ℂ) else 0 := by
  split_ifs with ha
  · subst ha; simp [eP_zero]
  · have he_ne1 : eP P a ≠ 1 := by
      dsimp [eP]
      intro h1
      have harg := Complex.exp_eq_one_iff.mp h1
      obtain ⟨k, hk⟩ := harg
      have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime P).pos
      have hval_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha (by
        have := ZMod.natCast_zmod_val a; rw [h, Nat.cast_zero] at this; exact this.symm))
      have hval_lt : a.val < P := a.val_lt
      have hC : ((a.val : ℝ) / (P : ℝ) : ℂ) * (2 * Real.pi * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        have hrew : (2 * Real.pi * Complex.I * (a.val : ℂ) / (P : ℂ)) =
            ((a.val : ℝ) / (P : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [← hrew, hk]
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hEqC := mul_right_cancel₀ h2pi_ne hC
      have hEqR : (a.val : ℝ) / (P : ℝ) = (k : ℝ) := by exact_mod_cast hEqC
      have h0 : (0 : ℝ) < (k : ℝ) := by rw [← hEqR]; positivity
      have h1' : (k : ℝ) < 1 := by rw [← hEqR]; exact (div_lt_one hP_pos).mpr (by exact_mod_cast hval_lt)
      have hk0 : (0 : ℤ) < k := by exact_mod_cast h0
      have hk1 : k < 1 := by exact_mod_cast h1'
      omega
    have hshift : eP P a * ∑ x : ZMod P, eP P (a * x) = ∑ x : ZMod P, eP P (a * x) := by
      rw [Finset.mul_sum]
      have hrew : ∀ x : ZMod P, eP P a * eP P (a * x) = eP P (a * (x + 1)) := by
        intro x; rw [← eP_add]; congr 1; ring
      simp_rw [hrew]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod P)) _ _ (fun _ => rfl)
    have hzero : (eP P a - 1) * ∑ x : ZMod P, eP P (a * x) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr he_ne1)

private lemma sum_eP_torusDot {D P : ℕ} [Fact (Nat.Prime P)] (ξ : Fin D → ℤ) :
    ∑ x : Fin D → ZMod P, eP P (torusDot ξ x) =
      if (∀ i : Fin D, (ξ i : ZMod P) = 0) then (P : ℂ) ^ D else 0 := by
  have hfac : ∑ x : Fin D → ZMod P, eP P (torusDot ξ x) =
      ∏ i : Fin D, ∑ t : ZMod P, eP P ((ξ i : ZMod P) * t) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [torusDot]
    clear * -
    induction (Finset.univ : Finset (Fin D)) using Finset.induction_on with
    | empty => simp [eP_zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, eP_add, ih]
  rw [hfac]
  simp_rw [sum_eP_mul]
  split_ifs with hall
  · calc ∏ i : Fin D, (if (ξ i : ZMod P) = 0 then (P : ℂ) else 0)
        = ∏ _i : Fin D, (P : ℂ) := Finset.prod_congr rfl fun i _ => by simp [hall i]
      _ = (P : ℂ) ^ D := by simp
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Jordan's inequality on `[-1/2, 1/2]`: `2 |u| ≤ |sin(π u)|`. -/
private lemma two_mul_abs_le_abs_sin_pi {u : ℝ} (hu : |u| ≤ 1 / 2) :
    2 * |u| ≤ |Real.sin (Real.pi * u)| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 ≤ Real.pi * |u| := mul_nonneg (le_of_lt hpi) (abs_nonneg u)
  have h2 : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith
  have hsin := Real.mul_le_sin h1 h2
  have hlhs : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp
  rw [hlhs] at hsin
  have habs_eq : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by rw [abs_of_nonneg hu0] at h2; linarith))
    · rw [abs_of_nonpos hu0, mul_neg, Real.sin_neg]
      have hsin_nn : 0 ≤ Real.sin (Real.pi * (-u)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by rw [abs_of_nonpos hu0] at h2; linarith)
      rw [mul_neg, Real.sin_neg] at hsin_nn
      rw [abs_of_nonpos (by linarith)]
  linarith

/-- Lower bound `4 ‖a‖_𝕋 ≤ ‖1 - e_P(a)‖` on `ZMod P`. -/
private lemma four_mul_torusNorm1_le_norm_one_sub_eP {P : ℕ} [NeZero P] (a : ZMod P) :
    4 * torusNorm1 P a ≤ ‖1 - eP P a‖ := by
  let u : ℝ := (balRep P a : ℝ) / (P : ℝ)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hu_le : |u| ≤ 1 / 2 := by
    have h := torusNorm1_le_half (P := P) a
    dsimp [torusNorm1] at h
    dsimp [u]; rw [abs_div, abs_of_pos hP_pos]; exact h
  have hnorm_eq : ‖1 - eP P a‖ = 2 * |Real.sin (Real.pi * u)| := by
    rw [← balRep_coe_eq a, eP_intCast]
    have hθ : (2 * Real.pi * Complex.I * (balRep P a : ℂ) / (P : ℂ)) =
        ((2 * (Real.pi * u) : ℝ) : ℂ) * Complex.I := by
      dsimp [u]; push_cast; ring
    rw [hθ]
    have hfact : (1 : ℂ) - Complex.exp (((2 * (Real.pi * u) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((-(Real.pi * u) : ℝ) : ℂ) * Complex.I) -
           Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · have : (((Real.pi * u : ℝ) : ℂ) * Complex.I + ((-(Real.pi * u) : ℝ) : ℂ) * Complex.I) = 0 := by
          push_cast; ring
        rw [this, Complex.exp_zero]
      · congr 1; push_cast; ring
    rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsin : Complex.exp (((-(Real.pi * u) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((Real.pi * u : ℝ) : ℂ) * Complex.I) =
        ((-2 * Real.sin (Real.pi * u) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      simp [Real.cos_neg, Real.sin_neg]; ring
    rw [hsin, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hnorm_eq]
  have hjord := two_mul_abs_le_abs_sin_pi hu_le
  have htn : torusNorm1 P a = |u| := by
    dsimp [torusNorm1, u]
    rw [abs_div, abs_of_pos hP_pos]
  rw [htn]; linarith

/-- **Appendix B (`con_w`, Hunter `arXiv:2111.01099` Lemma B.1)**:
Discrete Fejér weight `w : ℤ → ℝ` supported on `[-X/5, X/5]` with `∑ w ≥ X`, nonnegative real
Fourier transform `ŵ(β) ≥ 0`, and quadratic decay `ŵ(β) ≤ 128 · X⁻¹ · ‖β‖_𝕋⁻²`. -/
private lemma con_w {X P : ℕ} [NeZero P] (hX : 10 ≤ X) :
    ∃ (w : ℤ → ℝ) (w_hat : ZMod P → ℝ),
      (∀ n : ℤ, 0 ≤ w n) ∧
      (∀ n : ℤ, (X / 5 : ℤ) < |n| → w n = 0) ∧
      (∀ β : ZMod P, 0 ≤ w_hat β) ∧
      ((X : ℝ) ≤ ∑ n ∈ Finset.Icc (-(X / 5 : ℤ)) (X / 5 : ℤ), w n) ∧
      (∀ β : ZMod P,
        ∑ n ∈ Finset.Icc (-(X / 5 : ℤ)) (X / 5 : ℤ), (w n : ℂ) * eP P ((n : ZMod P) * β) =
          (w_hat β : ℂ)) ∧
      (∀ β : ZMod P, β ≠ 0 →
        w_hat β ≤ 128 / ((X : ℝ) * (torusNorm1 P β) ^ 2)) := by
  let L : ℕ := X / 10
  have hL1 : 1 ≤ L := by omega
  have h2L : 2 * L ≤ X / 5 := by omega
  let I_L : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let I_X : Finset ℤ := Finset.Icc (-(X / 5 : ℤ)) (X / 5 : ℤ)
  let cnt (n : ℤ) : ℕ := (I_L.filter (fun a => -(L : ℤ) ≤ n - a ∧ n - a ≤ (L : ℤ))).card
  let w (n : ℤ) : ℝ := (100 / (X : ℝ)) * (cnt n : ℝ)
  let S (β : ZMod P) : ℂ := ∑ a ∈ I_L, eP P ((a : ZMod P) * β)
  let w_hat (β : ZMod P) : ℝ := (100 / (X : ℝ)) * ‖S β‖ ^ 2
  refine ⟨w, w_hat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; dsimp [w]; positivity
  · intro n hn
    dsimp [w, cnt]
    have hemp : I_L.filter (fun a => -(L : ℤ) ≤ n - a ∧ n - a ≤ (L : ℤ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a ha
      rw [Finset.mem_Icc] at ha
      intro hna
      have h1 : |n| ≤ 2 * (L : ℤ) := by
        rw [abs_le]; constructor <;> omega
      omega
    rw [hemp]; simp
  · intro β; dsimp [w_hat]; positivity
  · -- Sum of `w`: `(100 / X) * (2 L + 1)^2 ≥ X`!
    have hsum_cnt : ∑ n ∈ I_X, cnt n = I_L.card * I_L.card := by
      rw [← Finset.card_product]
      have hpart := Finset.card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => p.1 + p.2)
        (s := I_L ×ˢ I_L) (t := I_X) (fun p hp => by
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
          rw [Finset.mem_coe, Finset.mem_Icc]; dsimp only; constructor <;> omega)
      rw [hpart]
      refine Finset.sum_congr rfl fun n _ => ?_
      refine Finset.card_bij (fun a _ => (a, n - a)) ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_filter, Finset.mem_Icc] at ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ha.1, Finset.mem_Icc.mpr ha.2⟩,
          by ring⟩
      · intro a₁ _ a₂ _ h; exact congrArg Prod.fst h
      · intro ⟨a, b⟩ hab
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hab
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hab.1.1, by omega⟩, Prod.ext rfl (by omega)⟩
    have hIL_card : I_L.card = 2 * L + 1 := by
      dsimp [I_L]; rw [Int.card_Icc]; omega
    have hsum_w : ∑ n ∈ I_X, w n = (100 / (X : ℝ)) * ((2 * L + 1 : ℕ) : ℝ) ^ 2 := by
      dsimp [w]
      rw [← Finset.mul_sum, ← Nat.cast_sum, hsum_cnt, hIL_card, sq, Nat.cast_mul]
    rw [hsum_w]
    have h5 : X ≤ 5 * (2 * L + 1) + 4 := by omega
    have h2 : X ≤ 10 * L + 9 := by omega
    have h5' : X ≤ 5 * (2 * L + 1) + 4 := h5
    -- Note `10 * L + 9 = 5 * (2 * L + 1) + 4 ≤ 10 * (2 * L + 1)` since `L ≥ 1` (`2 L + 1 ≥ 3`)!
    have h10 : X ≤ 10 * (2 * L + 1) := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq : (X : ℝ) ^ 2 ≤ 100 * ((2 * L + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : (X : ℝ) ≤ 10 * ((2 * L + 1 : ℕ) : ℝ) := by exact_mod_cast h10
      nlinarith
    rw [show (100 / (X : ℝ)) * ((2 * L + 1 : ℕ) : ℝ) ^ 2 =
      (100 * ((2 * L + 1 : ℕ) : ℝ) ^ 2) / (X : ℝ) by ring, le_div_iff₀ hX_pos]
    nlinarith
  · -- Exact Fourier transform identity: `∑ w(n) e_P(n β) = (100 / X) * ‖S β‖^2`!
    intro β
    have hS_norm : ((‖S β‖ : ℂ) ^ 2) = S β * (starRingEnd ℂ) (S β) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hstar : (starRingEnd ℂ) (S β) = S β := by
      dsimp [S]
      rw [map_sum]
      refine Finset.sum_bij (fun a _ => -a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
      · intro a₁ _ a₂ _ h; omega
      · intro b hb; refine ⟨-b, ?_, neg_neg b⟩; rw [Finset.mem_Icc] at hb ⊢; omega
      · intro a _
        rw [← eP_neg]; congr 1; push_cast; ring
    have hprod : S β * S β = ∑ n ∈ I_X, (cnt n : ℂ) * eP P ((n : ZMod P) * β) := by
      dsimp [S]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hpart := (Finset.sum_fiberwise_of_maps_to (s := I_L ×ˢ I_L) (t := I_X)
        (g := fun p : ℤ × ℤ => p.1 + p.2)
        (f := fun p : ℤ × ℤ => eP P ((p.1 : ZMod P) * β) * eP P ((p.2 : ZMod P) * β))
        (fun p hp => by
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
          rw [Finset.mem_Icc]; constructor <;> omega)).symm
      rw [hpart]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hterm : ∀ p ∈ (I_L ×ˢ I_L).filter (fun p => p.1 + p.2 = n),
          eP P ((p.1 : ZMod P) * β) * eP P ((p.2 : ZMod P) * β) = eP P ((n : ZMod P) * β) := by
        intro ⟨a, b⟩ hp
        rw [Finset.mem_filter] at hp
        rw [← eP_add, ← hp.2]; congr 1; push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_eq : ((I_L ×ˢ I_L).filter (fun p => p.1 + p.2 = n)).card = cnt n := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro ⟨a, b⟩ hp
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hp.1.1, by omega⟩
        · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
          rw [Finset.mem_filter] at h₁ h₂
          dsimp only at h; ext <;> [exact h; omega]
        · intro a ha
          rw [Finset.mem_filter, Finset.mem_Icc] at ha
          exact ⟨(a, n - a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ha.1, Finset.mem_Icc.mpr ha.2⟩, by ring⟩, rfl⟩
      rw [hcard_eq]
    dsimp [w, w_hat]
    push_cast
    rw [hS_norm, hstar, hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  · -- Quadratic decay bound: for `β ≠ 0`, `‖S β‖ ≤ 2 / ‖1 - e_P(β)‖ ≤ 1 / (2 ‖β‖_𝕋)`!
    intro β hβ
    have htn_pos : 0 < torusNorm1 P β := by
      dsimp [torusNorm1]
      have hbal_ne : balRep P β ≠ 0 := by
        intro h0; have := balRep_coe_eq β; rw [h0, Int.cast_zero] at this; exact hβ this.symm
      have : (0 : ℝ) < |(balRep P β : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hbal_ne)
      exact div_pos this (Nat.cast_pos.mpr (NeZero.pos P))
    have hnorm_denom := four_mul_torusNorm1_le_norm_one_sub_eP β
    have hdenom_pos : 0 < ‖1 - eP P β‖ := lt_of_lt_of_le (by positivity) hnorm_denom
    have hgeom_id : (1 - eP P β) * S β =
        eP P ((-(L : ℤ) : ZMod P) * β) - eP P ((((L : ℤ) + 1 : ℤ) : ZMod P) * β) := by
      dsimp [S]
      rw [sub_mul, one_mul, Finset.mul_sum]
      have hshift : ∑ a ∈ I_L, eP P β * eP P ((a : ZMod P) * β) =
          ∑ b ∈ Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) + 1), eP P ((b : ZMod P) * β) := by
        refine Finset.sum_bij (fun a _ => a + 1) ?_ ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
        · intro a₁ _ a₂ _ h; omega
        · intro b hb; refine ⟨b - 1, ?_, sub_add_cancel b 1⟩; rw [Finset.mem_Icc] at hb ⊢; omega
        · intro a _; rw [← eP_add]; congr 1; push_cast; ring
      rw [hshift]
      have hI1 : I_L = insert (-(L : ℤ)) (Finset.Icc (-(L : ℤ) + 1) (L : ℤ)) := by
        ext x; simp only [I_L, Finset.mem_Icc, Finset.mem_insert]; omega
      have hI2 : Finset.Icc (-(L : ℤ) + 1) ((L : ℤ) + 1) =
          insert ((L : ℤ) + 1) (Finset.Icc (-(L : ℤ) + 1) (L : ℤ)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI1, Finset.sum_insert (by simp), hI2, Finset.sum_insert (by simp)]
      have h1 : (((-(L : ℤ) : ℤ) : ZMod P) * β) = (-(L : ZMod P)) * β := by push_cast; rfl
      have h2 : ((((L : ℤ) + 1 : ℤ) : ZMod P) * β) = ((L : ZMod P) + 1) * β := by push_cast; rfl
      rw [h1, h2]; push_cast; ring
    have hS_le : ‖S β‖ ≤ 2 / ‖1 - eP P β‖ := by
      rw [le_div_iff₀ hdenom_pos, mul_comm, ← norm_mul, hgeom_id]
      calc ‖eP P ((-(L : ℤ) : ZMod P) * β) - eP P ((((L : ℤ) + 1 : ℤ) : ZMod P) * β)‖
          ≤ ‖eP P ((-(L : ℤ) : ZMod P) * β)‖ + ‖eP P ((((L : ℤ) + 1 : ℤ) : ZMod P) * β)‖ :=
            norm_sub_le _ _
        _ = 1 + 1 := by rw [eP_norm, eP_norm]
        _ = 2 := by norm_num
    have hS_le2 : ‖S β‖ ≤ 1 / (2 * torusNorm1 P β) := by
      calc ‖S β‖ ≤ 2 / ‖1 - eP P β‖ := hS_le
        _ ≤ 2 / (4 * torusNorm1 P β) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hnorm_denom
        _ = 1 / (2 * torusNorm1 P β) := by ring
    have hS_sq : ‖S β‖ ^ 2 ≤ 1 / (4 * (torusNorm1 P β) ^ 2) := by
      calc ‖S β‖ ^ 2 ≤ (1 / (2 * torusNorm1 P β)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hS_le2 2
        _ = 1 / (4 * (torusNorm1 P β) ^ 2) := by ring
    dsimp [w_hat]
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (100 / (X : ℝ)) * ‖S β‖ ^ 2
        ≤ (100 / (X : ℝ)) * (1 / (4 * (torusNorm1 P β) ^ 2)) :=
          mul_le_mul_of_nonneg_left hS_sq (by positivity)
      _ = 25 / ((X : ℝ) * (torusNorm1 P β) ^ 2) := by ring
      _ ≤ 128 / ((X : ℝ) * (torusNorm1 P β) ^ 2) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Recursive natural-number Fourier coefficients of `(∑_{i : Fin D} (2 + e_P(x_i) + e_P(-x_i)))^k`. -/
private def fejerCoeffs (D : ℕ) : ℕ → (Fin D → ℤ) → ℕ
  | 0, ξ => if ξ = 0 then 1 else 0
  | k + 1, ξ =>
    2 * D * fejerCoeffs D k ξ +
    ∑ i : Fin D, (fejerCoeffs D k (ξ - Pi.single i 1) + fejerCoeffs D k (ξ + Pi.single i 1))

private lemma fejerCoeffs_supp {D : ℕ} :
    ∀ (k : ℕ) (ξ : Fin D → ℤ), (∃ i : Fin D, (k : ℤ) < |ξ i|) → fejerCoeffs D k ξ = 0 := by
  intro k
  induction k with
  | zero =>
    intro ξ ⟨i, hi⟩
    have hne : ξ ≠ 0 := by intro h; subst h; simp at hi
    simp [fejerCoeffs, hne]
  | succ k ih =>
    intro ξ ⟨i₀, hi₀⟩
    dsimp [fejerCoeffs]
    have h1 : fejerCoeffs D k ξ = 0 := ih ξ ⟨i₀, by omega⟩
    have h2 : ∀ i : Fin D,
        fejerCoeffs D k (ξ - Pi.single i 1) + fejerCoeffs D k (ξ + Pi.single i 1) = 0 := by
      intro i
      have ha : fejerCoeffs D k (ξ - Pi.single i 1) = 0 := by
        apply ih; refine ⟨i₀, ?_⟩
        by_cases heq : i = i₀
        · subst heq; simp only [Pi.sub_apply, Pi.single_eq_same]
          have := abs_sub_abs_le_abs_sub (ξ i) 1; norm_num at this; omega
        · simp only [Pi.sub_apply, Pi.single_eq_of_ne (Ne.symm heq), sub_zero]; omega
      have hb : fejerCoeffs D k (ξ + Pi.single i 1) = 0 := by
        apply ih; refine ⟨i₀, ?_⟩
        by_cases heq : i = i₀
        · subst heq; simp only [Pi.add_apply, Pi.single_eq_same]
          have := abs_sub_abs_le_abs_sub (ξ i) (-1); simp only [sub_neg_eq_add, abs_neg, abs_one] at this; omega
        · simp only [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm heq), add_zero]; omega
      omega
    rw [h1, Finset.sum_eq_zero (fun i _ => h2 i)]; simp

/-- Exact finite-sum expansion of `(∑_i (2 + e_P(x_i) + e_P(-x_i)))^k` over the integer box `[-k, k]^D`. -/
private lemma fejerPoly_expand {D P : ℕ} [NeZero P] :
    ∀ (k : ℕ) (x : Fin D → ZMod P),
      (∑ i : Fin D, ((2 : ℂ) + eP P (x i) + eP P (-(x i)))) ^ k =
        ∑ ξ ∈ Fintype.piFinset (fun _ : Fin D => Finset.Icc (-(k : ℤ)) (k : ℤ)),
          (fejerCoeffs D k ξ : ℂ) * eP P (torusDot ξ x) := by
  intro k
  induction k with
  | zero =>
    intro x
    have hbox : Fintype.piFinset (fun _ : Fin D => Finset.Icc (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ)) = {0} := by
      ext ξ; simp only [Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_singleton, funext_iff,
        Pi.zero_apply, Nat.cast_zero, neg_zero]
      constructor
      · intro h i; have := h i; omega
      · intro h i; rw [h i]; omega
    rw [pow_zero, hbox, Finset.sum_singleton]
    simp [fejerCoeffs, torusDot_zero_left, eP_zero]
  | succ k ih =>
    intro x
    let B_k : Finset (Fin D → ℤ) := Fintype.piFinset (fun _ : Fin D => Finset.Icc (-(k : ℤ)) (k : ℤ))
    let B_s : Finset (Fin D → ℤ) := Fintype.piFinset (fun _ : Fin D => Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ))
    have hsub : B_k ⊆ B_s := by
      intro ξ hξ; rw [Fintype.mem_piFinset] at hξ ⊢
      intro i; have := Finset.mem_Icc.mp (hξ i); exact Finset.mem_Icc.mpr (by omega)
    rw [pow_succ', ih x]
    have hbase : ∑ i : Fin D, ((2 : ℂ) + eP P (x i) + eP P (-(x i))) =
        ((2 * D : ℕ) : ℂ) + ∑ i : Fin D, (eP P (x i) + eP P (-(x i))) := by
      have : ∀ i : Fin D, ((2 : ℂ) + eP P (x i) + eP P (-(x i))) =
          (2 : ℂ) + (eP P (x i) + eP P (-(x i))) := fun i => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast; ring
    rw [hbase, add_mul]
    -- Term 1: `2 D * ∑_{ξ ∈ B_k} c_k(ξ) e(ξ · x) = ∑_{ξ ∈ B_s} (2 D c_k(ξ)) e(ξ · x)`!
    have ht1 : ((2 * D : ℕ) : ℂ) * ∑ ξ ∈ B_k, (fejerCoeffs D k ξ : ℂ) * eP P (torusDot ξ x) =
        ∑ ξ ∈ B_s, ((2 * D * fejerCoeffs D k ξ : ℕ) : ℂ) * eP P (torusDot ξ x) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_subset hsub fun ξ _ hξ => ?_).trans (Finset.sum_congr rfl fun ξ _ => ?_)
      · have hnot : ∃ i : Fin D, (k : ℤ) < |ξ i| := by
          by_contra hall; push Not at hall
          apply hξ; rw [Fintype.mem_piFinset]; intro i
          exact Finset.mem_Icc.mpr (abs_le.mp (hall i))
        rw [fejerCoeffs_supp k ξ hnot]; simp
      · push_cast; ring
    -- Term 2: for each `i`, `e(x_i) * ∑_{ξ ∈ B_k} c_k(ξ) e(ξ·x) = ∑_{η ∈ B_s} c_k(η - e_i) e(η·x)`!
    have ht2 : (∑ i : Fin D, (eP P (x i) + eP P (-(x i)))) *
        ∑ ξ ∈ B_k, (fejerCoeffs D k ξ : ℂ) * eP P (torusDot ξ x) =
        ∑ ξ ∈ B_s, ((∑ i : Fin D, (fejerCoeffs D k (ξ - Pi.single i 1) +
            fejerCoeffs D k (ξ + Pi.single i 1)) : ℕ) : ℂ) * eP P (torusDot ξ x) := by
      rw [Finset.sum_mul]
      have hterm_i : ∀ i : Fin D,
          (eP P (x i) + eP P (-(x i))) * ∑ ξ ∈ B_k, (fejerCoeffs D k ξ : ℂ) * eP P (torusDot ξ x) =
          ∑ η ∈ B_s, ((fejerCoeffs D k (η - Pi.single i 1) + fejerCoeffs D k (η + Pi.single i 1) : ℕ) : ℂ) *
            eP P (torusDot η x) := by
        intro i
        rw [add_mul, Finset.mul_sum, Finset.mul_sum]
        have hpos_shift : ∑ ξ ∈ B_k, eP P (x i) * ((fejerCoeffs D k ξ : ℂ) * eP P (torusDot ξ x)) =
            ∑ η ∈ B_s, (fejerCoeffs D k (η - Pi.single i 1) : ℂ) * eP P (torusDot η x) := by
          have h1 : ∑ ξ ∈ B_k, eP P (x i) * ((fejerCoeffs D k ξ : ℂ) * eP P (torusDot ξ x)) =
              ∑ η ∈ B_k.image (fun ξ => ξ + Pi.single i 1),
                (fejerCoeffs D k (η - Pi.single i 1) : ℂ) * eP P (torusDot η x) := by
            rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [add_sub_cancel_right, torusDot_add_left, eP_add]
            have hsingle : torusDot (Pi.single i (1 : ℤ)) x = x i := by
              dsimp [torusDot]
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hne; simp [Pi.single_eq_of_ne hne]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [hsingle]; ring
          rw [h1]
          refine Finset.sum_subset ?_ ?_
          · intro η hη
            obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hη
            rw [Fintype.mem_piFinset] at hξ ⊢
            intro j
            have hj := Finset.mem_Icc.mp (hξ j)
            by_cases hji : j = i
            · subst hji; simp only [Pi.add_apply, Pi.single_eq_same, Finset.mem_Icc]; omega
            · simp only [Pi.add_apply, Pi.single_eq_of_ne hji, add_zero, Finset.mem_Icc]; omega
          · intro η _ hη_not
            have hnot_mem : η - Pi.single i 1 ∉ B_k := fun hm =>
              hη_not (Finset.mem_image.mpr ⟨η - Pi.single i 1, hm, sub_add_cancel _ _⟩)
            have hex : ∃ j : Fin D, (k : ℤ) < |((η - Pi.single i (1 : ℤ)) : Fin D → ℤ) j| := by
              by_contra hall; push Not at hall
              apply hnot_mem; rw [Fintype.mem_piFinset]; intro j
              exact Finset.mem_Icc.mpr (abs_le.mp (hall j))
            rw [fejerCoeffs_supp k _ hex]; simp
        have hneg_shift : ∑ ξ ∈ B_k, eP P (-(x i)) * ((fejerCoeffs D k ξ : ℂ) * eP P (torusDot ξ x)) =
            ∑ η ∈ B_s, (fejerCoeffs D k (η + Pi.single i 1) : ℂ) * eP P (torusDot η x) := by
          have h1 : ∑ ξ ∈ B_k, eP P (-(x i)) * ((fejerCoeffs D k ξ : ℂ) * eP P (torusDot ξ x)) =
              ∑ η ∈ B_k.image (fun ξ => ξ - Pi.single i 1),
                (fejerCoeffs D k (η + Pi.single i 1) : ℂ) * eP P (torusDot η x) := by
            rw [Finset.sum_image (fun a _ b _ h => sub_left_inj.mp h)]
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [sub_add_cancel]
            have htd : torusDot (ξ - Pi.single i 1) x = torusDot ξ x + -(x i) := by
              have : ξ - Pi.single i 1 = ξ + (-1 : ℤ) • Pi.single i 1 := by
                ext j; simp [sub_eq_add_neg]
              rw [this, torusDot_add_left, torusDot_int_smul_left]
              have hsingle : torusDot (Pi.single i (1 : ℤ)) x = x i := by
                dsimp [torusDot]
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hne; simp [Pi.single_eq_of_ne hne]
                · intro h; exact absurd (Finset.mem_univ i) h
              rw [hsingle]; push_cast; ring
            rw [htd, eP_add]; ring
          rw [h1]
          refine Finset.sum_subset ?_ ?_
          · intro η hη
            obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hη
            rw [Fintype.mem_piFinset] at hξ ⊢
            intro j
            have hj := Finset.mem_Icc.mp (hξ j)
            by_cases hji : j = i
            · subst hji; simp only [Pi.sub_apply, Pi.single_eq_same, Finset.mem_Icc]; omega
            · simp only [Pi.sub_apply, Pi.single_eq_of_ne hji, sub_zero, Finset.mem_Icc]; omega
          · intro η _ hη_not
            have hnot_mem : η + Pi.single i 1 ∉ B_k := fun hm =>
              hη_not (Finset.mem_image.mpr ⟨η + Pi.single i 1, hm, add_sub_cancel_right _ _⟩)
            have hex : ∃ j : Fin D, (k : ℤ) < |((η + Pi.single i (1 : ℤ)) : Fin D → ℤ) j| := by
              by_contra hall; push Not at hall
              apply hnot_mem; rw [Fintype.mem_piFinset]; intro j
              exact Finset.mem_Icc.mpr (abs_le.mp (hall j))
            rw [fejerCoeffs_supp k _ hex]; simp
        rw [hpos_shift, hneg_shift, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun η _ => by push_cast; ring
      simp_rw [hterm_i]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun η _ => by rw [← Finset.sum_mul]; push_cast; rfl
    rw [ht1, ht2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    dsimp [fejerCoeffs]; push_cast; ring

/-- Real-valued Fejér base polynomial `p₁(x) = ∑_i 4 cos^2(π balRep(x_i) / P)` on `(ZMod P)^D`. -/
private noncomputable def fejerBaseP1 {D P : ℕ} (x : Fin D → ZMod P) : ℝ :=
  ∑ i : Fin D, 4 * (Real.cos (Real.pi * ((balRep P (x i) : ℝ) / (P : ℝ)))) ^ 2

private lemma fejerBaseP1_eqC {D P : ℕ} [NeZero P] (x : Fin D → ZMod P) :
    (fejerBaseP1 x : ℂ) = ∑ i : Fin D, ((2 : ℂ) + eP P (x i) + eP P (-(x i))) := by
  dsimp [fejerBaseP1]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsum : eP P (x i) + eP P (-(x i)) = ((2 * (eP P (x i)).re : ℝ) : ℂ) := by
    rw [eP_neg (x i), Complex.add_conj]
  rw [add_assoc, hsum, eP_re_balRep]
  have hcos : 4 * (Real.cos (Real.pi * ((balRep P (x i) : ℝ) / (P : ℝ)))) ^ 2 =
      2 + 2 * Real.cos (2 * Real.pi * (balRep P (x i) : ℝ) / (P : ℝ)) := by
    have harg : 2 * Real.pi * (balRep P (x i) : ℝ) / (P : ℝ) =
        2 * (Real.pi * ((balRep P (x i) : ℝ) / (P : ℝ))) := by ring
    rw [harg, Real.cos_two_mul]; ring
  have hcosC : ((4 * (Real.cos (Real.pi * ((balRep P (x i) : ℝ) / (P : ℝ)))) ^ 2 : ℝ) : ℂ) =
      ((2 + 2 * Real.cos (2 * Real.pi * (balRep P (x i) : ℝ) / (P : ℝ)) : ℝ) : ℂ) :=
    congrArg Complex.ofReal hcos
  simpa using hcosC

private lemma fejerBaseP1_avg {D P k : ℕ} [Fact (Nat.Prime P)] (hkP : k < P) :
    (∑ x : Fin D → ZMod P, (fejerBaseP1 x) ^ k) / (P : ℝ) ^ D = (fejerCoeffs D k 0 : ℝ) := by
  let box_k : Finset (Fin D → ℤ) := Fintype.piFinset (fun _ : Fin D => Finset.Icc (-(k : ℤ)) (k : ℤ))
  have hsumC : ∑ x : Fin D → ZMod P, ((fejerBaseP1 x : ℂ) ^ k) = (fejerCoeffs D k 0 : ℂ) * (P : ℂ) ^ D := by
    have hrew_p1 : ∀ x : Fin D → ZMod P, (fejerBaseP1 x : ℂ) ^ k =
        ∑ ξ ∈ box_k, (fejerCoeffs D k ξ : ℂ) * eP P (torusDot ξ x) := by
      intro x; rw [fejerBaseP1_eqC x]; exact fejerPoly_expand k x
    simp_rw [hrew_p1]
    rw [Finset.sum_comm]
    have hterm : ∀ ξ ∈ box_k,
        ∑ x : Fin D → ZMod P, (fejerCoeffs D k ξ : ℂ) * eP P (torusDot ξ x) =
        if ξ = 0 then (fejerCoeffs D k 0 : ℂ) * (P : ℂ) ^ D else 0 := by
      intro ξ hξ
      rw [← Finset.mul_sum, sum_eP_torusDot]
      have hiff : (∀ i : Fin D, (ξ i : ZMod P) = 0) ↔ ξ = 0 := by
        constructor
        · intro hall; ext i
          have hdvd : (P : ℤ) ∣ ξ i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp (hall i)
          have hbi := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hξ) i)
          have hlt : |ξ i| < (P : ℤ) := by
            have hle : |ξ i| ≤ (k : ℤ) := abs_le.mpr hbi
            have hkP' : (k : ℤ) < (P : ℤ) := by exact_mod_cast hkP
            omega
          obtain ⟨q, hq⟩ := hdvd
          have hq0 : q = 0 := by
            by_contra hne
            have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
            have hPpos : (0 : ℤ) < (P : ℤ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime P).pos
            rw [hq, abs_mul, abs_of_pos hPpos] at hlt; nlinarith
          simp [hq, hq0]
        · intro h i; subst h; simp
      split_ifs with h1 h2 h2
      · subst h2; rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have h0_mem : (0 : Fin D → ℤ) ∈ box_k := by
      rw [Fintype.mem_piFinset]; intro i; simp
    simp [h0_mem]
  have hsumR : ∑ x : Fin D → ZMod P, (fejerBaseP1 x) ^ k = (fejerCoeffs D k 0 : ℝ) * (P : ℝ) ^ D := by
    have h1 : ((∑ x : Fin D → ZMod P, (fejerBaseP1 x) ^ k : ℝ) : ℂ) =
        (((fejerCoeffs D k 0 : ℝ) * (P : ℝ) ^ D : ℝ) : ℂ) := by
      push_cast; exact hsumC
    exact Complex.ofReal_injective h1
  have hPD_ne : (P : ℝ) ^ D ≠ 0 := pow_ne_zero D (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime P).ne_zero)
  rw [hsumR, mul_div_cancel_right₀ _ hPD_ne]

private lemma fejerCoeffs_le_zero {D P k : ℕ} [Fact (Nat.Prime P)] (h2kP : 2 * k < P)
    (ξ : Fin D → ℤ) :
    (fejerCoeffs D k ξ : ℝ) ≤ (fejerCoeffs D k 0 : ℝ) := by
  let box_k : Finset (Fin D → ℤ) := Fintype.piFinset (fun _ : Fin D => Finset.Icc (-(k : ℤ)) (k : ℤ))
  by_cases hin : ξ ∈ box_k
  · have hsumC : ∑ x : Fin D → ZMod P, ((fejerBaseP1 x : ℂ) ^ k) * eP P (torusDot (-ξ) x) =
        (fejerCoeffs D k ξ : ℂ) * (P : ℂ) ^ D := by
      have hrew_p1 : ∀ x : Fin D → ZMod P, (fejerBaseP1 x : ℂ) ^ k =
          ∑ η ∈ box_k, (fejerCoeffs D k η : ℂ) * eP P (torusDot η x) := by
        intro x; rw [fejerBaseP1_eqC x]; exact fejerPoly_expand k x
      simp_rw [hrew_p1, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ η ∈ box_k,
          ∑ x : Fin D → ZMod P, (fejerCoeffs D k η : ℂ) * eP P (torusDot η x) * eP P (torusDot (-ξ) x) =
          if η = ξ then (fejerCoeffs D k ξ : ℂ) * (P : ℂ) ^ D else 0 := by
        intro η hη
        have hrew : ∀ x, (fejerCoeffs D k η : ℂ) * eP P (torusDot η x) * eP P (torusDot (-ξ) x) =
            (fejerCoeffs D k η : ℂ) * eP P (torusDot (η + -ξ) x) := by
          intro x; rw [mul_assoc, ← eP_add, ← torusDot_add_left]
        simp_rw [hrew, ← Finset.mul_sum, sum_eP_torusDot]
        have hiff : (∀ i : Fin D, ((η + -ξ) i : ZMod P) = 0) ↔ η = ξ := by
          constructor
          · intro hall; ext i
            have hdvd : (P : ℤ) ∣ (η i - ξ i) := by
              have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp (hall i)
              simpa [sub_eq_add_neg] using h1
            have hηi := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hη) i)
            have hξi := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hin) i)
            have hlt : |η i - ξ i| < (P : ℤ) := by
              have h2k : 2 * (k : ℤ) < (P : ℤ) := by exact_mod_cast h2kP
              have hle : |η i - ξ i| ≤ 2 * (k : ℤ) := by rw [abs_le]; constructor <;> omega
              omega
            obtain ⟨q, hq⟩ := hdvd
            have hq0 : q = 0 := by
              by_contra hne
              have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
              have hPpos : (0 : ℤ) < (P : ℤ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime P).pos
              rw [hq, abs_mul, abs_of_pos hPpos] at hlt; nlinarith
            rw [hq0, mul_zero] at hq; omega
          · intro h i; subst h; simp
        split_ifs with h1 h2 h2
        · subst h2; rfl
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hin]
    have hnorm_le : (fejerCoeffs D k ξ : ℝ) * (P : ℝ) ^ D ≤
        ∑ x : Fin D → ZMod P, (fejerBaseP1 x) ^ k := by
      have h1 : ‖(fejerCoeffs D k ξ : ℂ) * (P : ℂ) ^ D‖ = (fejerCoeffs D k ξ : ℝ) * (P : ℝ) ^ D := by
        rw [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
      rw [← h1, ← hsumC]
      calc ‖∑ x : Fin D → ZMod P, ((fejerBaseP1 x : ℂ) ^ k) * eP P (torusDot (-ξ) x)‖
          ≤ ∑ x : Fin D → ZMod P, ‖((fejerBaseP1 x : ℂ) ^ k) * eP P (torusDot (-ξ) x)‖ := norm_sum_le _ _
        _ = ∑ x : Fin D → ZMod P, (fejerBaseP1 x) ^ k := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [norm_mul, eP_norm, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    have hPD_pos : (0 : ℝ) < (P : ℝ) ^ D := pow_pos (Nat.cast_pos.mpr (Fact.out : Nat.Prime P).pos) D
    rw [← fejerBaseP1_avg (D := D) (P := P) (k := k) (by omega), le_div_iff₀ hPD_pos]
    exact hnorm_le
  · have hex : ∃ i : Fin D, (k : ℤ) < |ξ i| := by
      by_contra hall; push Not at hall
      apply hin; rw [Fintype.mem_piFinset]; intro i
      exact Finset.mem_Icc.mpr (abs_le.mp (hall i))
    rw [fejerCoeffs_supp k ξ hex]; simp

private lemma fejerCoeffs_zero_gt {s P : ℕ} [Fact (Nat.Prime P)] (hs : 200 ≤ s)
    (hP : 100 * (100 * s ^ 2) ^ 12 < P) :
    let D : ℕ := 100 * s ^ 2
    let k : ℕ := D ^ 12
    2 * ((4 : ℝ) ^ k * ((D : ℝ) - 1 / ((100 * D ^ 9 : ℕ) : ℝ)) ^ k) < (fejerCoeffs D k 0 : ℝ) := by
  intro D k
  have hD_pos : 0 < D := by dsimp [D]; nlinarith
  have hD_ge : 4000000 ≤ D := by dsimp [D]; nlinarith
  have hk_pos : 0 < k := pow_pos hD_pos 12
  have hk_lt_P : k < P := by
    have hP' : 100 * k < P := hP
    omega
  have havg_p1 : (∑ x : Fin D → ZMod P, (fejerBaseP1 x) ^ k) / (P : ℝ) ^ D = (fejerCoeffs D k 0 : ℝ) :=
    fejerBaseP1_avg hk_lt_P
  let δ_cut : ℝ := 1 / ((100 * D ^ 9 : ℕ) : ℝ)
  let M_cut : ℝ := (4 : ℝ) ^ k * ((D : ℝ) - δ_cut) ^ k
  change 2 * M_cut < (fejerCoeffs D k 0 : ℝ)
  let r_box : ℕ := P / (4 * D ^ 6)
  have hr_pos : 1 ≤ r_box := by
    have h1 : 4 * D ^ 6 ≤ P := by
      have hD1 : 1 ≤ D := by omega
      have hpow : D ^ 6 ≤ D ^ 12 := Nat.pow_le_pow_right hD1 (by omega)
      have hP' : 100 * D ^ 12 < P := hP
      nlinarith
    exact Nat.div_pos h1 (by positivity)
  have hr_2lt : 2 * (r_box : ℤ) < (P : ℤ) := by
    have hmul : r_box * (4 * D ^ 6) ≤ P := Nat.div_mul_le_self P (4 * D ^ 6)
    have hD6 : 1 ≤ D ^ 6 := pow_pos hD_pos 6
    have h4 : 4 * r_box ≤ P := by
      have : r_box * 4 ≤ r_box * (4 * D ^ 6) := Nat.mul_le_mul_left r_box (by nlinarith)
      linarith
    have hr1 : 1 ≤ r_box := hr_pos
    omega
  let Small1 : Finset (ZMod P) := (Finset.Icc (-(r_box : ℤ)) (r_box : ℤ)).image (fun z : ℤ => (z : ZMod P))
  let SmallBox : Finset (Fin D → ZMod P) := Fintype.piFinset (fun _ : Fin D => Small1)
  have hSmall1_card : Small1.card = 2 * r_box + 1 := by
    have hinj : Set.InjOn (fun z : ℤ => (z : ZMod P)) (Finset.Icc (-(r_box : ℤ)) (r_box : ℤ) : Set ℤ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      have ha_abs : |a| ≤ (r_box : ℤ) := abs_le.mpr ha
      have hb_abs : |b| ≤ (r_box : ℤ) := abs_le.mpr hb
      have ha_lt : 2 * |a| < (P : ℤ) := by omega
      have hb_lt : 2 * |b| < (P : ℤ) := by omega
      have := congrArg (balRep P) hab
      rwa [balRep_intCast ha_lt, balRep_intCast hb_lt] at this
    rw [Finset.card_image_of_injOn hinj, Int.card_Icc]; omega
  have hSmall1_ge : (P : ℝ) / (4 * (D : ℝ) ^ 6) ≤ (Small1.card : ℝ) := by
    rw [hSmall1_card]
    have h1 : P < (r_box + 1) * (4 * D ^ 6) := by
      have := Nat.lt_mul_div_succ P (by positivity : 0 < 4 * D ^ 6)
      rw [mul_comm] at this; exact this
    have h2 : (P : ℝ) < ((r_box : ℝ) + 1) * (4 * (D : ℝ) ^ 6) := by exact_mod_cast h1
    have h3 : (r_box : ℝ) + 1 ≤ ((2 * r_box + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hSmallBox_card : ((P : ℝ) / (4 * (D : ℝ) ^ 6)) ^ D ≤ (SmallBox.card : ℝ) := by
    rw [Fintype.card_piFinset_const, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hSmall1_ge D
  have hP_posR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime P).pos
  have hon_box : ∀ x ∈ SmallBox, (1 / 4 : ℝ) * (4 * (D : ℝ)) ^ k ≤ (fejerBaseP1 x) ^ k := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx
    have hcoord : ∀ i : Fin D, 1 - 1 / (k : ℝ) ≤ (Real.cos (Real.pi * ((balRep P (x i) : ℝ) / (P : ℝ)))) ^ 2 := by
      intro i
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp (hx i)
      rw [Finset.mem_Icc] at hz
      have hz_abs : |z| ≤ (r_box : ℤ) := abs_le.mpr hz
      have hbal : balRep P (x i) = z := by
        rw [← hzx]; exact balRep_intCast (by omega)
      have hu_abs : |(balRep P (x i) : ℝ) / (P : ℝ)| ≤ 1 / (4 * (D : ℝ) ^ 6) := by
        rw [hbal, abs_div, abs_of_pos hP_posR]
        have hz_le : |(z : ℝ)| ≤ (r_box : ℝ) := by exact_mod_cast hz_abs
        have hrP : (r_box : ℝ) * (4 * (D : ℝ) ^ 6) ≤ (P : ℝ) := by
          exact_mod_cast (Nat.div_mul_le_self P (4 * D ^ 6))
        rw [div_le_div_iff₀ hP_posR (by positivity)]
        have h4D : (0 : ℝ) ≤ 4 * (D : ℝ) ^ 6 := by positivity
        nlinarith
      have hsin_le : (Real.sin (Real.pi * ((balRep P (x i) : ℝ) / (P : ℝ)))) ^ 2 ≤ 1 / (k : ℝ) := by
        have h1 : |Real.sin (Real.pi * ((balRep P (x i) : ℝ) / (P : ℝ)))| ≤
            Real.pi / (4 * (D : ℝ) ^ 6) := by
          calc |Real.sin (Real.pi * ((balRep P (x i) : ℝ) / (P : ℝ)))|
              ≤ |Real.pi * ((balRep P (x i) : ℝ) / (P : ℝ))| := Real.abs_sin_le_abs
            _ = Real.pi * |(balRep P (x i) : ℝ) / (P : ℝ)| := by rw [abs_mul, abs_of_pos Real.pi_pos]
            _ ≤ Real.pi * (1 / (4 * (D : ℝ) ^ 6)) := mul_le_mul_of_nonneg_left hu_abs (le_of_lt Real.pi_pos)
            _ = Real.pi / (4 * (D : ℝ) ^ 6) := by ring
        have h2 : (Real.sin (Real.pi * ((balRep P (x i) : ℝ) / (P : ℝ)))) ^ 2 ≤
            (Real.pi / (4 * (D : ℝ) ^ 6)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos]
        have h3 : (Real.pi / (4 * (D : ℝ) ^ 6)) ^ 2 ≤ 1 / (k : ℝ) := by
          have hk_eq : (k : ℝ) = (D : ℝ) ^ 12 := by dsimp [k]; push_cast; rfl
          rw [hk_eq, div_pow, mul_pow, ← pow_mul]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hD12_pos : (0 : ℝ) < (D : ℝ) ^ 12 := pow_pos (Nat.cast_pos.mpr hD_pos) 12
          norm_num at hpi_sq ⊢
          nlinarith
        exact h2.trans h3
      have hcs := Real.sin_sq_add_cos_sq (Real.pi * ((balRep P (x i) : ℝ) / (P : ℝ)))
      linarith
    have hp1_ge : 4 * (D : ℝ) * (1 - 1 / (k : ℝ)) ≤ fejerBaseP1 x := by
      dsimp [fejerBaseP1]
      calc 4 * (D : ℝ) * (1 - 1 / (k : ℝ))
          = ∑ _i : Fin D, 4 * (1 - 1 / (k : ℝ)) := by simp; ring
        _ ≤ ∑ i : Fin D, 4 * (Real.cos (Real.pi * ((balRep P (x i) : ℝ) / (P : ℝ)))) ^ 2 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcoord i) (by norm_num)
    have hpow_ge : (1 / 4 : ℝ) ≤ (1 - 1 / (k : ℝ)) ^ k := by
      have hk2 : 2 ≤ k := by dsimp [k]; exact le_trans (by norm_num : 2 ≤ 4000000) (hD_ge.trans (Nat.le_self_pow (by omega) D))
      have h1mk_pos : 0 < 1 - 1 / (k : ℝ) := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
        linarith
      have hinv_le : (1 - 1 / (k : ℝ))⁻¹ ≤ Real.exp (1 / ((k : ℝ) - 1)) := by
        have heq : (1 - 1 / (k : ℝ))⁻¹ = 1 + 1 / ((k : ℝ) - 1) := by
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by
            have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
            linarith
          field_simp; ring
        rw [heq]
        linarith [Real.add_one_le_exp (1 / ((k : ℝ) - 1))]
      have hpow_inv : ((1 - 1 / (k : ℝ)) ^ k)⁻¹ ≤ 4 := by
        rw [← inv_pow]
        calc ((1 - 1 / (k : ℝ))⁻¹) ^ k
            ≤ (Real.exp (1 / ((k : ℝ) - 1))) ^ k := pow_le_pow_left₀ (by positivity) hinv_le k
          _ = Real.exp ((k : ℝ) / ((k : ℝ) - 1)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (5 / 4) := by
              refine Real.exp_le_exp.mpr ?_
              have hk5 : (5 : ℝ) ≤ (k : ℝ) := by
                have : 5 ≤ k := le_trans (by norm_num : 5 ≤ 4000000) (hD_ge.trans (Nat.le_self_pow (by omega) D))
                exact_mod_cast this
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          _ ≤ 4 := by
              have h1 : Real.exp (5 / 8 : ℝ) ≤ 2 := by
                have hb := Real.exp_bound (x := (5 / 8 : ℝ)) (n := 3) (by norm_num) (by norm_num)
                rw [abs_le] at hb
                simp [Finset.sum_range_succ, Nat.factorial] at hb
                norm_num at hb; linarith
              calc Real.exp (5 / 4 : ℝ) = Real.exp (5 / 8 : ℝ) * Real.exp (5 / 8 : ℝ) := by
                    rw [← Real.exp_add]; congr 1; norm_num
                _ ≤ 2 * 2 := mul_le_mul h1 h1 (by positivity) (by norm_num)
                _ = 4 := by norm_num
      rw [inv_le_comm₀ (pow_pos h1mk_pos k) (by norm_num)] at hpow_inv
      linarith
    calc (1 / 4 : ℝ) * (4 * (D : ℝ)) ^ k
        ≤ (1 - 1 / (k : ℝ)) ^ k * (4 * (D : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_right hpow_ge (by positivity)
      _ = (4 * (D : ℝ) * (1 - 1 / (k : ℝ))) ^ k := by rw [← mul_pow]; ring
      _ ≤ (fejerBaseP1 x) ^ k := pow_le_pow_left₀ (by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ this (by positivity)
          exact mul_nonneg (by positivity) (by linarith)) hp1_ge k
  have havg_lb : (1 / 4 : ℝ) * (4 * (D : ℝ) ^ 6) ^ (-(D : ℤ)) * (4 * (D : ℝ)) ^ k ≤
      (fejerCoeffs D k 0 : ℝ) := by
    rw [← havg_p1]
    have hsum_ge : (SmallBox.card : ℝ) * ((1 / 4 : ℝ) * (4 * (D : ℝ)) ^ k) ≤
        ∑ x : Fin D → ZMod P, (fejerBaseP1 x) ^ k := by
      calc (SmallBox.card : ℝ) * ((1 / 4 : ℝ) * (4 * (D : ℝ)) ^ k)
          = ∑ _x ∈ SmallBox, ((1 / 4 : ℝ) * (4 * (D : ℝ)) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ SmallBox, (fejerBaseP1 x) ^ k := Finset.sum_le_sum hon_box
        _ ≤ ∑ x : Fin D → ZMod P, (fejerBaseP1 x) ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
              pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) k
    have hPD_pos : (0 : ℝ) < (P : ℝ) ^ D := pow_pos (Nat.cast_pos.mpr (Fact.out : Nat.Prime P).pos) D
    rw [le_div_iff₀ hPD_pos]
    have hlhs : (1 / 4 : ℝ) * (4 * (D : ℝ) ^ 6) ^ (-(D : ℤ)) * (4 * (D : ℝ)) ^ k * (P : ℝ) ^ D =
        ((P : ℝ) / (4 * (D : ℝ) ^ 6)) ^ D * ((1 / 4 : ℝ) * (4 * (D : ℝ)) ^ k) := by
      rw [zpow_neg, zpow_natCast, div_pow]; ring
    rw [hlhs]
    exact (mul_le_mul_of_nonneg_right hSmallBox_card (by positivity)).trans hsum_ge
  have hM_ub : 2 * M_cut ≤ 2 * Real.exp (-((D : ℝ) ^ 2 / 100)) * (4 * (D : ℝ)) ^ k := by
    have hfac : M_cut = (4 * (D : ℝ)) ^ k * (1 - 1 / (100 * (D : ℝ) ^ 10)) ^ k := by
      have hbase : (D : ℝ) - δ_cut = (D : ℝ) * (1 - 1 / (100 * (D : ℝ) ^ 10)) := by
        have hδ_eq : δ_cut = 1 / (100 * (D : ℝ) ^ 9) := by dsimp only [δ_cut]; push_cast; rfl
        have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hδ_eq]; field_simp
      dsimp only [M_cut]
      rw [hbase, mul_pow, mul_pow, mul_assoc]
    rw [hfac]
    have h1sub : 1 - 1 / (100 * (D : ℝ) ^ 10) ≤ Real.exp (-(1 / (100 * (D : ℝ) ^ 10))) := by
      linarith [Real.add_one_le_exp (-(1 / (100 * (D : ℝ) ^ 10)))]
    have h1sub_nn : 0 ≤ 1 - 1 / (100 * (D : ℝ) ^ 10) := by
      have : (1 : ℝ) ≤ 100 * (D : ℝ) ^ 10 := by
        have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
        have : (1 : ℝ) ≤ (D : ℝ) ^ 10 := one_le_pow₀ this
        linarith
      have : 1 / (100 * (D : ℝ) ^ 10) ≤ 1 := div_le_one_of_le₀ this (by positivity)
      linarith
    have hpow_exp : (1 - 1 / (100 * (D : ℝ) ^ 10)) ^ k ≤ Real.exp (-((D : ℝ) ^ 2 / 100)) := by
      calc (1 - 1 / (100 * (D : ℝ) ^ 10)) ^ k
          ≤ (Real.exp (-(1 / (100 * (D : ℝ) ^ 10)))) ^ k := pow_le_pow_left₀ h1sub_nn h1sub k
        _ = Real.exp (-((D : ℝ) ^ 2 / 100)) := by
            rw [← Real.exp_nat_mul]; congr 1
            have hk_eq : (k : ℝ) = (D : ℝ) ^ 12 := by dsimp only [k]; push_cast; rfl
            have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [hk_eq]; field_simp
    have : 2 * ((4 * (D : ℝ)) ^ k * (1 - 1 / (100 * (D : ℝ) ^ 10)) ^ k) ≤
        2 * ((4 * (D : ℝ)) ^ k * Real.exp (-((D : ℝ) ^ 2 / 100))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_exp (by positivity)) (by norm_num)
    linarith
  have hcomp : 2 * Real.exp (-((D : ℝ) ^ 2 / 100)) < (1 / 4 : ℝ) * (4 * (D : ℝ) ^ 6) ^ (-(D : ℤ)) := by
    rw [zpow_neg, zpow_natCast, Real.exp_neg]
    have h1 : 8 * (4 * (D : ℝ) ^ 6) ^ D < Real.exp ((D : ℝ) ^ 2 / 100) := by
      have hlogD : Real.log (D : ℝ) ≤ 20 * (s : ℝ) := by
        have hD_eq : (D : ℝ) = (10 * (s : ℝ)) ^ 2 := by dsimp only [D]; push_cast; ring
        rw [hD_eq, Real.log_pow, Nat.cast_ofNat]
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 10 * (s : ℝ))
        linarith
      have hlt_log : Real.log (8 * (4 * (D : ℝ) ^ 6) ^ D) < (D : ℝ) ^ 2 / 100 := by
        have h4D6 : 4 * (D : ℝ) ^ 6 ≤ (D : ℝ) ^ 7 := by
          have : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 4 ≤ D by omega)
          calc 4 * (D : ℝ) ^ 6 ≤ (D : ℝ) * (D : ℝ) ^ 6 := mul_le_mul_of_nonneg_right this (by positivity)
            _ = (D : ℝ) ^ 7 := by ring
        have h8_le : (8 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 8 ≤ D by omega)
        have hprod_le : 8 * (4 * (D : ℝ) ^ 6) ^ D ≤ (D : ℝ) ^ (7 * D + 1) := by
          calc 8 * (4 * (D : ℝ) ^ 6) ^ D
              ≤ (D : ℝ) * ((D : ℝ) ^ 7) ^ D :=
                mul_le_mul h8_le (pow_le_pow_left₀ (by positivity) h4D6 D) (by positivity) (by positivity)
            _ = (D : ℝ) ^ (7 * D + 1) := by rw [← pow_mul, pow_succ']
        have h1' : Real.log (8 * (4 * (D : ℝ) ^ 6) ^ D) ≤ ((7 * D + 1 : ℕ) : ℝ) * Real.log (D : ℝ) := by
          calc Real.log (8 * (4 * (D : ℝ) ^ 6) ^ D)
              ≤ Real.log ((D : ℝ) ^ (7 * D + 1)) := Real.log_le_log (by positivity) hprod_le
            _ = ((7 * D + 1 : ℕ) : ℝ) * Real.log (D : ℝ) := Real.log_pow _ _
        have h8D : ((7 * D + 1 : ℕ) : ℝ) ≤ 8 * (D : ℝ) := by
          have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
          push_cast; linarith
        have h2' : ((7 * D + 1 : ℕ) : ℝ) * Real.log (D : ℝ) ≤ 160 * (D : ℝ) * (s : ℝ) := by
          have hlog_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD_pos)
          calc ((7 * D + 1 : ℕ) : ℝ) * Real.log (D : ℝ)
              ≤ (8 * (D : ℝ)) * (20 * (s : ℝ)) := mul_le_mul h8D hlogD hlog_nn (by positivity)
            _ = 160 * (D : ℝ) * (s : ℝ) := by ring
        have hs_R : (200 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        have hD_R : (D : ℝ) = 100 * (s : ℝ) ^ 2 := by dsimp only [D]; push_cast; ring
        have h3' : 160 * (D : ℝ) * (s : ℝ) < (D : ℝ) ^ 2 / 100 := by
          rw [hD_R]; nlinarith
        linarith
      calc 8 * (4 * (D : ℝ) ^ 6) ^ D
          = Real.exp (Real.log (8 * (4 * (D : ℝ) ^ 6) ^ D)) := (Real.exp_log (by positivity)).symm
        _ < Real.exp ((D : ℝ) ^ 2 / 100) := Real.exp_lt_exp.mpr hlt_log
    rw [show (1 / 4 : ℝ) * ((4 * (D : ℝ) ^ 6) ^ D)⁻¹ = 1 / (4 * (4 * (D : ℝ) ^ 6) ^ D) by ring,
      show 2 * (Real.exp ((D : ℝ) ^ 2 / 100))⁻¹ = 2 / Real.exp ((D : ℝ) ^ 2 / 100) by ring,
      div_lt_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  have hstrict : 2 * Real.exp (-((D : ℝ) ^ 2 / 100)) * (4 * (D : ℝ)) ^ k <
      (1 / 4 : ℝ) * (4 * (D : ℝ) ^ 6) ^ (-(D : ℤ)) * (4 * (D : ℝ)) ^ k :=
    mul_lt_mul_of_pos_right hcomp (by positivity)
  linarith

private lemma con_chi {s P : ℕ} [Fact (Nat.Prime P)] (hs : 200 ≤ s)
    (hP : 100 * (100 * s ^ 2) ^ 12 < P) :
    let D : ℕ := 100 * s ^ 2
    let k : ℕ := D ^ 12
    ∃ (χ : (Fin D → ZMod P) → ℝ) (χ_hat : (Fin D → ℤ) → ℝ),
      (∀ x : Fin D → ZMod P, (1 : ℝ) / ((100 * s * D ^ 4 : ℕ) : ℝ) ≤ torusInfNorm P x → χ x ≤ 0) ∧
      (∀ ξ : Fin D → ℤ, 0 ≤ χ_hat ξ) ∧
      (∀ ξ : Fin D → ℤ, (∃ i : Fin D, (k : ℤ) < |ξ i|) → χ_hat ξ = 0) ∧
      χ_hat 0 = 1 ∧
      (∀ ξ : Fin D → ℤ, χ_hat ξ ≤ 3) ∧
      (∀ x : Fin D → ZMod P,
        (χ x : ℂ) = ∑ ξ ∈ Fintype.piFinset (fun _ : Fin D => Finset.Icc (-(k : ℤ)) (k : ℤ)),
          (χ_hat ξ : ℂ) * eP P (torusDot ξ x)) := by
  intro D k
  have hD_pos : 0 < D := by dsimp [D]; nlinarith
  have h2k_lt_P : 2 * k < P := by
    have hP' : 100 * k < P := hP
    omega
  let box_k : Finset (Fin D → ℤ) := Fintype.piFinset (fun _ : Fin D => Finset.Icc (-(k : ℤ)) (k : ℤ))
  let δ_cut : ℝ := 1 / ((100 * D ^ 9 : ℕ) : ℝ)
  let M_cut : ℝ := (4 : ℝ) ^ k * ((D : ℝ) - δ_cut) ^ k
  have hfejer_gt : 2 * M_cut < (fejerCoeffs D k 0 : ℝ) := fejerCoeffs_zero_gt hs hP
  let Z : ℝ := (fejerCoeffs D k 0 : ℝ) - M_cut
  have hM_pos : 0 < M_cut := by
    dsimp only [M_cut, δ_cut]
    have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by dsimp [D]; nlinarith)
    have hδ_lt : 1 / ((100 * D ^ 9 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (show 1 < 100 * D ^ 9 by nlinarith [pow_pos hD_pos 9])
    exact mul_pos (by positivity) (pow_pos (by linarith) k)
  have hZ_gt_M : M_cut < Z := by dsimp only [Z]; linarith
  have hZ_pos : 0 < Z := hM_pos.trans hZ_gt_M
  let χ (x : Fin D → ZMod P) : ℝ := ((fejerBaseP1 x) ^ k - M_cut) / Z
  let χ_hat (ξ : Fin D → ℤ) : ℝ :=
    if ξ = 0 then 1 else (fejerCoeffs D k ξ : ℝ) / Z
  refine ⟨χ, χ_hat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) `torusInfNorm P x ≥ 1 / (100 * s * D^4) → χ x ≤ 0`!
    intro x hinf
    dsimp only [χ]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt hZ_pos)
    have hsup : ∃ i₀ : Fin D, (1 : ℝ) / ((100 * s * D ^ 4 : ℕ) : ℝ) ≤ torusNorm1 P (x i₀) := by
      by_contra hall; push Not at hall
      have hlt : torusInfNorm P x < (1 : ℝ) / ((100 * s * D ^ 4 : ℕ) : ℝ) :=
        (torusInfNorm_lt_iff hD_pos x).mpr hall
      linarith
    obtain ⟨i₀, hi₀⟩ := hsup
    have hP_posR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime P).pos
    have hcos_i₀ : (Real.cos (Real.pi * ((balRep P (x i₀) : ℝ) / (P : ℝ)))) ^ 2 ≤ 1 - δ_cut := by
      have hu_le : |(balRep P (x i₀) : ℝ) / (P : ℝ)| ≤ 1 / 2 := by
        have h := torusNorm1_le_half (P := P) (x i₀)
        dsimp [torusNorm1] at h
        rwa [abs_div, abs_of_pos hP_posR]
      have hjord := two_mul_abs_le_abs_sin_pi hu_le
      have htn_eq : |(balRep P (x i₀) : ℝ) / (P : ℝ)| = torusNorm1 P (x i₀) := by
        dsimp [torusNorm1]; rw [abs_div, abs_of_pos hP_posR]
      have hsin_ge : δ_cut ≤ (Real.sin (Real.pi * ((balRep P (x i₀) : ℝ) / (P : ℝ)))) ^ 2 := by
        have h1 : (1 : ℝ) / ((100 * s * D ^ 4 : ℕ) : ℝ) ≤ |Real.sin (Real.pi * ((balRep P (x i₀) : ℝ) / (P : ℝ)))| := by
          rw [htn_eq] at hjord
          have htn_nn : 0 ≤ torusNorm1 P (x i₀) := torusNorm1_nonneg P (x i₀)
          linarith
        have h2 : ((1 : ℝ) / ((100 * s * D ^ 4 : ℕ) : ℝ)) ^ 2 ≤
            (Real.sin (Real.pi * ((balRep P (x i₀) : ℝ) / (P : ℝ)))) ^ 2 := by
          rw [← sq_abs (Real.sin _)]
          exact pow_le_pow_left₀ (by positivity) h1 2
        have h3 : δ_cut = ((1 : ℝ) / ((100 * s * D ^ 4 : ℕ) : ℝ)) ^ 2 := by
          dsimp [δ_cut, D]; push_cast; ring
        linarith
      have hcs := Real.sin_sq_add_cos_sq (Real.pi * ((balRep P (x i₀) : ℝ) / (P : ℝ)))
      linarith
    have hp1_le : fejerBaseP1 x ≤ 4 * ((D : ℝ) - δ_cut) := by
      dsimp [fejerBaseP1]
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin D))
        (fun i => 4 * (Real.cos (Real.pi * ((balRep P (x i) : ℝ) / (P : ℝ)))) ^ 2) (Finset.mem_univ i₀)
      rw [← hsplit]
      have hrest : ∑ i ∈ Finset.univ.erase i₀,
          4 * (Real.cos (Real.pi * ((balRep P (x i) : ℝ) / (P : ℝ)))) ^ 2 ≤
          ∑ _i ∈ Finset.univ.erase i₀, (4 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := Real.cos_sq_le_one (Real.pi * ((balRep P (x i) : ℝ) / (P : ℝ)))
        linarith
      have hcard_er : ((Finset.univ.erase i₀).card : ℝ) = (D : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub hD_pos, Nat.cast_one]
      rw [Finset.sum_const, nsmul_eq_mul, hcard_er] at hrest
      linarith
    have hp1_nn : 0 ≤ fejerBaseP1 x := Finset.sum_nonneg fun _ _ => by positivity
    have hpow_le : (fejerBaseP1 x) ^ k ≤ M_cut := by
      dsimp only [M_cut]; rw [← mul_pow]
      exact pow_le_pow_left₀ hp1_nn hp1_le k
    linarith
  · -- (2a) `0 ≤ χ_hat ξ`
    intro ξ; dsimp only [χ_hat]; split_ifs <;> positivity
  · -- (3a) `χ_hat ξ = 0` outside `box_k`
    intro ξ hξ
    have hne : ξ ≠ 0 := by obtain ⟨i, hi⟩ := hξ; intro h; subst h; simp at hi; omega
    dsimp only [χ_hat]; simp [hne, fejerCoeffs_supp k ξ hξ]
  · -- (4a) `χ_hat 0 = 1`
    simp [χ_hat]
  · -- (5a) `χ_hat ξ ≤ 3`
    intro ξ
    dsimp only [χ_hat]
    split_ifs with hξ0
    · norm_num
    · have hcoeff_le : (fejerCoeffs D k ξ : ℝ) ≤ (fejerCoeffs D k 0 : ℝ) :=
        fejerCoeffs_le_zero h2k_lt_P ξ
      rw [div_le_iff₀ hZ_pos]
      dsimp only [Z] at hZ_gt_M ⊢; linarith
  · -- (6) Exact Fourier inversion on `(ZMod P)^D`!
    intro x
    have h0_mem : (0 : Fin D → ℤ) ∈ box_k := by
      rw [Fintype.mem_piFinset]; intro i; simp
    have hexp : (fejerBaseP1 x : ℂ) ^ k = ∑ ξ ∈ box_k, (fejerCoeffs D k ξ : ℂ) * eP P (torusDot ξ x) := by
      rw [fejerBaseP1_eqC x]; exact fejerPoly_expand k x
    have hsplit : ∑ ξ ∈ box_k, (χ_hat ξ : ℂ) * eP P (torusDot ξ x) =
        (1 : ℂ) + ∑ ξ ∈ box_k.erase 0, ((fejerCoeffs D k ξ : ℂ) / (Z : ℂ)) * eP P (torusDot ξ x) := by
      rw [← Finset.add_sum_erase _ _ h0_mem]
      congr 1
      · simp [χ_hat, torusDot_zero_left, eP_zero]
      · refine Finset.sum_congr rfl fun ξ hξ => ?_
        have hne : ξ ≠ 0 := (Finset.mem_erase.mp hξ).1
        simp [χ_hat, hne]
    have hsplit2 : (fejerBaseP1 x : ℂ) ^ k =
        (fejerCoeffs D k 0 : ℂ) + ∑ ξ ∈ box_k.erase 0, (fejerCoeffs D k ξ : ℂ) * eP P (torusDot ξ x) := by
      rw [hexp, ← Finset.add_sum_erase _ _ h0_mem]
      simp [torusDot_zero_left, eP_zero]
    rw [hsplit]
    dsimp only [χ]
    have hZ_ne : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hZ_pos)
    push_cast
    rw [hsplit2, add_sub_right_comm, add_div]
    congr 1
    · have hZC : (Z : ℂ) = (fejerCoeffs D k 0 : ℂ) - (M_cut : ℂ) := by dsimp only [Z]; push_cast; rfl
      rw [← hZC, div_self hZ_ne]
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun ξ _ => by ring

/-! ### Part 3: Hunter's `arXiv:2111.01099` Construction on the Finite Torus `(ZMod P)^D` -/

/-- Cardinality of a `1`-dimensional ball `{t : ZMod P | ‖t‖_𝕋 ≤ R}` is at most `2 R P + 1`. -/
private lemma card_small_ball_ZMod {P : ℕ} [NeZero P] (R : ℝ) (hR : 0 ≤ R) :
    (((Finset.univ : Finset (ZMod P)).filter (fun t => torusNorm1 P t ≤ R)).card : ℝ) ≤
      2 * R * (P : ℝ) + 1 := by
  let r : ℕ := Nat.floor (R * (P : ℝ))
  have hsub : (Finset.univ : Finset (ZMod P)).filter (fun t => torusNorm1 P t ≤ R) ⊆
      (Finset.Icc (-(r : ℤ)) (r : ℤ)).image (fun z : ℤ => (z : ZMod P)) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    refine Finset.mem_image.mpr ⟨balRep P t, ?_, balRep_coe_eq t⟩
    rw [Finset.mem_Icc]
    have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
    have h1 : |(balRep P t : ℝ)| ≤ R * (P : ℝ) := (div_le_iff₀ hP_pos).mp ht.2
    have h2 : (balRep P t).natAbs ≤ r := by
      refine Nat.le_floor ?_
      have : ((balRep P t).natAbs : ℝ) = |(balRep P t : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      linarith
    have h3 : |balRep P t| ≤ (r : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast h2
    exact abs_le.mp h3
  have hcard : ((Finset.univ : Finset (ZMod P)).filter (fun t => torusNorm1 P t ≤ R)).card ≤
      2 * r + 1 := by
    calc ((Finset.univ : Finset (ZMod P)).filter (fun t => torusNorm1 P t ≤ R)).card
        ≤ ((Finset.Icc (-(r : ℤ)) (r : ℤ)).image (fun z : ℤ => (z : ZMod P))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc (-(r : ℤ)) (r : ℤ)).card := Finset.card_image_le
      _ = 2 * r + 1 := by rw [Int.card_Icc]; omega
  have hr_le : (r : ℝ) ≤ R * (P : ℝ) := Nat.floor_le (by positivity)
  have hcast : (((Finset.univ : Finset (ZMod P)).filter (fun t => torusNorm1 P t ≤ R)).card : ℝ) ≤
      2 * (r : ℝ) + 1 := by exact_mod_cast hcard
  linarith

/-- Cardinality of a `D`-dimensional `ℓ^∞` ball `{z : (ZMod P)^D | ‖z‖_{𝕋^D} ≤ R}` is `≤ (2 R P + 1)^D`. -/
private lemma card_small_infBall {D P : ℕ} [NeZero P] (hD : 0 < D) (R : ℝ) (hR : 0 ≤ R) :
    (((Finset.univ : Finset (Fin D → ZMod P)).filter (fun z => torusInfNorm P z ≤ R)).card : ℝ) ≤
      (2 * R * (P : ℝ) + 1) ^ D := by
  let S1 := (Finset.univ : Finset (ZMod P)).filter (fun t => torusNorm1 P t ≤ R)
  have heq : (Finset.univ : Finset (Fin D → ZMod P)).filter (fun z => torusInfNorm P z ≤ R) =
      Fintype.piFinset (fun _ : Fin D => S1) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, S1,
      torusInfNorm_le_iff hD]
  rw [heq, Fintype.card_piFinset_const, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (card_small_ball_ZMod R hR) D

/-- Covering of `ZMod P` by `P / step + 1` discrete intervals of exact length `step` (`1 ≤ step ≤ P`). -/
private lemma exists_box_cover_ZMod {P step : ℕ} [NeZero P] (hstep1 : 1 ≤ step) (hstepP : step ≤ P) :
    ∃ (B : Fin (P / step + 1) → Finset (ZMod P)),
      (∀ q, (B q).card = step) ∧
      (∀ t : ZMod P, ∃ q, t ∈ B q) ∧
      (∀ q, ∀ a ∈ B q, ∀ b ∈ B q, |balRep P (a - b)| < (step : ℤ)) := by
  let B : Fin (P / step + 1) → Finset (ZMod P) := fun q =>
    if q.val < P / step then
      (Finset.range step).image (fun r : ℕ => ((q.val * step + r : ℕ) : ZMod P))
    else
      (Finset.range step).image (fun r : ℕ => ((P - step + r : ℕ) : ZMod P))
  refine ⟨B, ?_, ?_, ?_⟩
  · intro q
    dsimp [B]
    split_ifs with hq
    · have hinj : Set.InjOn (fun r : ℕ => ((q.val * step + r : ℕ) : ZMod P)) (Finset.range step : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ hab
        rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
        have hlt1 : q.val * step + r₁ < P := by
          have : (q.val + 1) * step ≤ (P / step) * step := Nat.mul_le_mul_right step hq
          have h2 : (P / step) * step ≤ P := Nat.div_mul_le_self P step
          nlinarith
        have hlt2 : q.val * step + r₂ < P := by
          have : (q.val + 1) * step ≤ (P / step) * step := Nat.mul_le_mul_right step hq
          have h2 : (P / step) * step ≤ P := Nat.div_mul_le_self P step
          nlinarith
        have hv := congrArg ZMod.val hab
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
        omega
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    · have hinj : Set.InjOn (fun r : ℕ => ((P - step + r : ℕ) : ZMod P)) (Finset.range step : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ hab
        rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
        have hv := congrArg ZMod.val hab
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro t
    by_cases hlt : t.val < (P / step) * step
    · have hq : t.val / step < P / step := (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt
      refine ⟨⟨t.val / step, by omega⟩, ?_⟩
      simp only [B, hq, ↓reduceIte]
      refine Finset.mem_image.mpr ⟨t.val % step, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      have heq : t.val / step * step + t.val % step = t.val := by
        rw [mul_comm]; exact Nat.div_add_mod t.val step
      rw [heq, ZMod.natCast_zmod_val]
    · refine ⟨⟨P / step, Nat.lt_succ_self _⟩, ?_⟩
      simp only [B, lt_irrefl, ↓reduceIte]
      have hge : P - step ≤ t.val := by
        have h1 : P < (P / step + 1) * step := by
          have := Nat.lt_mul_div_succ P (by omega : 0 < step); rw [mul_comm] at this; exact this
        have h1' : P < (P / step) * step + step := by linarith
        have h2 : (P / step) * step ≤ t.val := by omega
        omega
      refine Finset.mem_image.mpr ⟨t.val - (P - step), Finset.mem_range.mpr (by have := t.val_lt; omega), ?_⟩
      have heq : P - step + (t.val - (P - step)) = t.val := by omega
      rw [heq, ZMod.natCast_zmod_val]
  · intro q a ha b hb
    dsimp [B] at ha hb
    split_ifs at ha hb with hq
    · obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hb
      rw [Finset.mem_range] at hr₁ hr₂
      have hsub : ((q.val * step + r₁ : ℕ) : ZMod P) - ((q.val * step + r₂ : ℕ) : ZMod P) =
          (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ZMod P) := by push_cast; ring
      rw [hsub]
      calc |balRep P (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ZMod P)|
          ≤ |(r₁ : ℤ) - (r₂ : ℤ)| := balRep_abs_le_of_int _
        _ < (step : ℤ) := by rw [abs_lt]; constructor <;> omega
    · obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hb
      rw [Finset.mem_range] at hr₁ hr₂
      have hsub : ((P - step + r₁ : ℕ) : ZMod P) - ((P - step + r₂ : ℕ) : ZMod P) =
          (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ZMod P) := by push_cast; ring
      rw [hsub]
      calc |balRep P (((r₁ : ℤ) - (r₂ : ℤ) : ℤ) : ZMod P)|
          ≤ |(r₁ : ℤ) - (r₂ : ℤ)| := balRep_abs_le_of_int _
        _ < (step : ℤ) := by rw [abs_lt]; constructor <;> omega

/-- Simple exponential inequality: `((A - B) : ℝ) ^ S ≤ A ^ S * Real.exp (-(B * S / A))`
for `0 ≤ B ≤ A`, `0 < A`. -/
private lemma sub_pow_le_mul_exp {A B : ℝ} (hA : 0 < A) (_hB0 : 0 ≤ B) (hBA : B ≤ A) (S : ℕ) :
    (A - B) ^ S ≤ A ^ S * Real.exp (-(B * (S : ℝ) / A)) := by
  have h1 : (A - B) / A ≤ Real.exp (-(B / A)) := by
    have heq : (A - B) / A = 1 - B / A := by field_simp
    rw [heq]; linarith [Real.add_one_le_exp (-(B / A))]
  have hpow : ((A - B) / A) ^ S ≤ Real.exp (-(B * (S : ℝ) / A)) := by
    calc ((A - B) / A) ^ S
        ≤ (Real.exp (-(B / A))) ^ S := pow_le_pow_left₀ (div_nonneg (by linarith) (le_of_lt hA)) h1 S
      _ = Real.exp (-(B * (S : ℝ) / A)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [div_pow, div_le_iff₀ (pow_pos hA S)] at hpow
  linarith

/-- Helper: `log D ≤ 20 * s` for `D = 100 * s^2` (`s ≥ 1`). -/
private lemma log_D_le_twenty_s {s : ℕ} (hs : 1 ≤ s) :
    Real.log ((100 * s ^ 2 : ℕ) : ℝ) ≤ 20 * (s : ℝ) := by
  have hD_eq : ((100 * s ^ 2 : ℕ) : ℝ) = (10 * (s : ℝ)) ^ 2 := by push_cast; ring
  rw [hD_eq, Real.log_pow, Nat.cast_ofNat]
  have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 10 * (s : ℝ))
  linarith

/-- Helper: `D^a < exp(D^b)` when `a * 20 * s < D^b` (`D = 100 s^2`, `s ≥ 1`). -/
private lemma D_pow_lt_exp {s a b : ℕ} (hs : 1 ≤ s)
    (hcmp : (a : ℝ) * (20 * (s : ℝ)) < ((100 * s ^ 2 : ℕ) : ℝ) ^ b) :
    ((100 * s ^ 2 : ℕ) : ℝ) ^ a < Real.exp (((100 * s ^ 2 : ℕ) : ℝ) ^ b) := by
  let D : ℕ := 100 * s ^ 2
  have hD_pos : (0 : ℝ) < (D : ℝ) := by dsimp [D]; positivity
  have hlog : Real.log ((D : ℝ) ^ a) < (D : ℝ) ^ b := by
    rw [Real.log_pow]
    have h1 := log_D_le_twenty_s hs
    have h2 : (a : ℝ) * Real.log (D : ℝ) ≤ (a : ℝ) * (20 * (s : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg a)
    linarith
  calc (D : ℝ) ^ a = Real.exp (Real.log ((D : ℝ) ^ a)) := (Real.exp_log (pow_pos hD_pos a)).symm
    _ < Real.exp ((D : ℝ) ^ b) := Real.exp_lt_exp.mpr hlog

open Classical in
/-- Helper for Proposition 2.1 (Part A): the set of center tuples failing Condition 1
(almost-3AP avoidance) has cardinality strictly less than `(1/4) * |Ω|`. -/
private lemma prop21_bad1_lt {s P : ℕ} [Fact (Nat.Prime P)]
    (hs : 200 ≤ s)
    (hP_step : 4 * (100 * s ^ 2) ^ (28 * s ^ 2) < P) :
    let d : ℕ := s ^ 2
    let D : ℕ := 100 * d
    let Y : ℕ := D ^ (4 * d)
    let S_size : ℕ := D ^ (100 * d)
    let Ω := (Fin Y × Fin S_size) → (Fin D → ZMod P)
    (((Finset.univ : Finset Ω).filter fun x =>
      ∃ p₁ p₂ p₃ : Fin Y × Fin S_size, ¬ (p₁ = p₂ ∧ p₂ = p₃) ∧
        torusInfNorm P (x p₁ - (2 : ZMod P) • x p₂ + x p₃) ≤ (10 : ℝ) / ((D ^ 4 : ℕ) : ℝ)).card : ℝ) <
      (1 / 4 : ℝ) * (Fintype.card Ω : ℝ) := by
  intro d D Y S_size Ω
  classical
  have hd_ge : 40000 ≤ d := by dsimp [d]; nlinarith
  have hD_ge : 4000000 ≤ D := by dsimp [D]; omega
  have hD_pos : 0 < D := by omega
  have hP_pos : 0 < P := (Fact.out : Nat.Prime P).pos
  let M : ℕ := Y * S_size
  have hM_eq : M = D ^ (104 * d) := by
    dsimp [M, Y, S_size]; rw [← pow_add]; congr 1; ring
  have hΩ_card : (Fintype.card Ω : ℝ) = ((P : ℝ) ^ D) ^ M := by
    dsimp [Ω, M]
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, ZMod.card]
    push_cast; rfl
  let Bad1 : Finset Ω := (Finset.univ : Finset Ω).filter fun x =>
    ∃ p₁ p₂ p₃ : Fin Y × Fin S_size, ¬ (p₁ = p₂ ∧ p₂ = p₃) ∧
      torusInfNorm P (x p₁ - (2 : ZMod P) • x p₂ + x p₃) ≤ (10 : ℝ) / ((D ^ 4 : ℕ) : ℝ)
  change (Bad1.card : ℝ) < (1 / 4 : ℝ) * (Fintype.card Ω : ℝ)
  have hP_step' : 4 * D ^ (28 * d) < P := hP_step
  have htriple : ∀ p₁ p₂ p₃ : Fin Y × Fin S_size, ¬ (p₁ = p₂ ∧ p₂ = p₃) →
      (((Finset.univ : Finset Ω).filter fun x =>
          torusInfNorm P (x p₁ - (2 : ZMod P) • x p₂ + x p₃) ≤ (10 : ℝ) / ((D ^ 4 : ℕ) : ℝ)).card : ℝ) ≤
        ((21 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) ^ D * (Fintype.card Ω : ℝ) := by
    intro p₁ p₂ p₃ hne
    have hunit2 : (2 : ZMod P) ≠ 0 := by
      intro h0
      have hdvd : P ∣ 2 := (ZMod.natCast_eq_zero_iff 2 P).mp h0
      have hP2 : P ≤ 2 := Nat.le_of_dvd (by omega) hdvd
      have hPgt : 4 < P := lt_of_le_of_lt (Nat.le_mul_of_pos_right 4 (pow_pos hD_pos _)) hP_step'
      omega
    have hlin_fiber : ∀ (p₀ : Fin Y × Fin S_size) (c₀ : ZMod P)
        (rest : ({p : Fin Y × Fin S_size // p ≠ p₀} → (Fin D → ZMod P)) → (Fin D → ZMod P)),
        c₀ ≠ 0 →
        (∀ x : Ω, x p₁ - (2 : ZMod P) • x p₂ + x p₃ =
          c₀ • x p₀ + rest (fun p => x p.val)) →
        (((Finset.univ : Finset Ω).filter fun x =>
            torusInfNorm P (x p₁ - (2 : ZMod P) • x p₂ + x p₃) ≤ (10 : ℝ) / ((D ^ 4 : ℕ) : ℝ)).card : ℝ) ≤
          ((21 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) ^ D * (Fintype.card Ω : ℝ) := by
      intro p₀ c₀ rest hc₀ hform
      let Ball := (Finset.univ : Finset (Fin D → ZMod P)).filter
        (fun z => torusInfNorm P z ≤ (10 : ℝ) / ((D ^ 4 : ℕ) : ℝ))
      have hbij : ((Finset.univ : Finset Ω).filter fun x =>
            torusInfNorm P (x p₁ - (2 : ZMod P) • x p₂ + x p₃) ≤ (10 : ℝ) / ((D ^ 4 : ℕ) : ℝ)).card =
          (Ball ×ˢ (Finset.univ : Finset ({p : Fin Y × Fin S_size // p ≠ p₀} → (Fin D → ZMod P)))).card := by
        refine Finset.card_bij (fun x _ => (x p₁ - (2 : ZMod P) • x p₂ + x p₃, fun p => x p.val)) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩, Finset.mem_univ _⟩
        · intro x₁ _ x₂ _ heq
          have hz : x₁ p₁ - (2 : ZMod P) • x₁ p₂ + x₁ p₃ = x₂ p₁ - (2 : ZMod P) • x₂ p₂ + x₂ p₃ :=
            congrArg Prod.fst heq
          have hr : (fun p : {p // p ≠ p₀} => x₁ p.val) = (fun p : {p // p ≠ p₀} => x₂ p.val) :=
            congrArg Prod.snd heq
          rw [hform x₁, hform x₂, hr] at hz
          have hc_eq : c₀ • x₁ p₀ = c₀ • x₂ p₀ := add_right_cancel hz
          have hx₀ : x₁ p₀ = x₂ p₀ := by
            ext i
            have := congrFun hc_eq i
            exact mul_left_cancel₀ hc₀ this
          ext p i
          by_cases hp : p = p₀
          · subst hp; exact congrFun hx₀ i
          · exact congrFun (congrFun hr ⟨p, hp⟩) i
        · intro ⟨z, r⟩ hzr
          rw [Finset.mem_product, Finset.mem_filter] at hzr
          let x : Ω := fun p => if h : p = p₀ then c₀⁻¹ • (z - rest r) else r ⟨p, h⟩
          have hrx : (fun p : {p // p ≠ p₀} => x p.val) = r := by
            ext ⟨p, hp⟩ i; simp [x, hp]
          have hzx : x p₁ - (2 : ZMod P) • x p₂ + x p₃ = z := by
            rw [hform x, hrx]
            have hx0 : x p₀ = c₀⁻¹ • (z - rest r) := by simp [x]
            rw [hx0, smul_smul, mul_inv_cancel₀ hc₀, one_smul, sub_add_cancel]
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx ▸ hzr.1.2⟩, ?_⟩
          ext
          · exact congrFun hzx _
          · exact congrFun (congrFun hrx _) _
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
        ZMod.card, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype_eq]
      have hBall_le : (Ball.card : ℝ) ≤ (2 * ((10 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) * (P : ℝ) + 1) ^ D :=
        card_small_infBall hD_pos _ (by positivity)
      have hstep1 : 2 * ((10 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) * (P : ℝ) + 1 ≤
          ((21 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) * (P : ℝ) := by
        have hP_gt_D4 : ((D ^ 4 : ℕ) : ℝ) < (P : ℝ) := by
          have h1 : D ^ 4 ≤ D ^ (28 * d) := Nat.pow_le_pow_right hD_pos (by omega)
          have h2 : D ^ 4 < P := by omega
          exact_mod_cast h2
        have hD4_pos : (0 : ℝ) < ((D ^ 4 : ℕ) : ℝ) := by positivity
        have : (1 : ℝ) ≤ (P : ℝ) / ((D ^ 4 : ℕ) : ℝ) := (one_le_div hD4_pos).mpr (le_of_lt hP_gt_D4)
        ring_nf at this ⊢; linarith
      have hBall_le2 : (Ball.card : ℝ) ≤ ((21 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) ^ D * (P : ℝ) ^ D := by
        calc (Ball.card : ℝ) ≤ (2 * ((10 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) * (P : ℝ) + 1) ^ D := hBall_le
          _ ≤ (((21 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) * (P : ℝ)) ^ D := pow_le_pow_left₀ (by positivity) hstep1 D
          _ = ((21 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) ^ D * (P : ℝ) ^ D := mul_pow _ _ D
      have hM_pos : 1 ≤ M := by rw [hM_eq]; exact pow_pos hD_pos _
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hΩ_card]
      calc (Ball.card : ℝ) * ((P : ℝ) ^ D) ^ (M - 1)
          ≤ (((21 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) ^ D * (P : ℝ) ^ D) * ((P : ℝ) ^ D) ^ (M - 1) :=
            mul_le_mul_of_nonneg_right hBall_le2 (by positivity)
        _ = ((21 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) ^ D * (((P : ℝ) ^ D) ^ (M - 1) * (P : ℝ) ^ D) := by ring
        _ = ((21 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) ^ D * ((P : ℝ) ^ D) ^ M := by
            rw [← pow_succ, Nat.sub_add_cancel hM_pos]
    by_cases h12 : p₁ = p₂
    · have h23 : p₂ ≠ p₃ := fun h => hne ⟨h12, h⟩
      refine hlin_fiber p₃ 1 (fun r => -(r ⟨p₂, h23⟩)) one_ne_zero (fun x => ?_)
      subst h12; rw [one_smul]; ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, two_mul]
      abel
    · by_cases h13 : p₁ = p₃
      · refine hlin_fiber p₁ 2 (fun r => -((2 : ZMod P) • r ⟨p₂, Ne.symm h12⟩)) hunit2 (fun x => ?_)
        subst h13; ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, two_mul]
        abel
      · refine hlin_fiber p₁ 1 (fun r => -((2 : ZMod P) • r ⟨p₂, Ne.symm h12⟩) + r ⟨p₃, Ne.symm h13⟩) one_ne_zero (fun x => ?_)
        rw [one_smul]; ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, two_mul]
        abel
  let Triples := (Finset.univ : Finset ((Fin Y × Fin S_size) × (Fin Y × Fin S_size) × (Fin Y × Fin S_size))).filter
    (fun t => ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2))
  have hBad1_sub : Bad1 ⊆ Triples.biUnion (fun t =>
      (Finset.univ : Finset Ω).filter fun x =>
        torusInfNorm P (x t.1 - (2 : ZMod P) • x t.2.1 + x t.2.2) ≤ (10 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) := by
    intro x hx
    obtain ⟨p₁, p₂, p₃, hne, hinf⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨(p₁, p₂, p₃), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinf⟩⟩
  have hcard_sum : (Bad1.card : ℝ) ≤ (M : ℝ) ^ 3 * (((21 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) ^ D * (Fintype.card Ω : ℝ)) := by
    have h1 : (Bad1.card : ℝ) ≤ ∑ t ∈ Triples,
        (((Finset.univ : Finset Ω).filter fun x =>
          torusInfNorm P (x t.1 - (2 : ZMod P) • x t.2.1 + x t.2.2) ≤ (10 : ℝ) / ((D ^ 4 : ℕ) : ℝ)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hBad1_sub).trans Finset.card_biUnion_le
    have h2 : ∑ t ∈ Triples,
        (((Finset.univ : Finset Ω).filter fun x =>
          torusInfNorm P (x t.1 - (2 : ZMod P) • x t.2.1 + x t.2.2) ≤ (10 : ℝ) / ((D ^ 4 : ℕ) : ℝ)).card : ℝ) ≤
        (Triples.card : ℝ) * (((21 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) ^ D * (Fintype.card Ω : ℝ)) := by
      calc _ ≤ ∑ _t ∈ Triples, (((21 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) ^ D * (Fintype.card Ω : ℝ)) :=
            Finset.sum_le_sum fun t ht => htriple t.1 t.2.1 t.2.2 (Finset.mem_filter.mp ht).2
        _ = (Triples.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hTri_le : (Triples.card : ℝ) ≤ (M : ℝ) ^ 3 := by
      have : Triples.card ≤ M ^ 3 := by
        calc Triples.card ≤ (Finset.univ : Finset ((Fin Y × Fin S_size) × (Fin Y × Fin S_size) × (Fin Y × Fin S_size))).card :=
              Finset.card_filter_le _ _
          _ = M ^ 3 := by simp [M]; ring
      exact_mod_cast this
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hTri_le (by positivity)))
  have hratio : (M : ℝ) ^ 3 * ((21 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) ^ D < 1 / 4 := by
    have h21 : (21 : ℝ) ^ 2 < (D : ℝ) := by
      have : 21 ^ 2 < D := by omega
      exact_mod_cast this
    have h21D : (21 : ℝ) ^ D ≤ (D : ℝ) ^ (50 * d) := by
      have hDeq : D = 2 * (50 * d) := by dsimp [D]; ring
      conv_lhs => rw [hDeq]
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (le_of_lt h21) (50 * d)
    have hM3 : (M : ℝ) ^ 3 = (D : ℝ) ^ (312 * d) := by
      rw [hM_eq]; push_cast; rw [← pow_mul]; congr 1; ring
    have hD4D : (((D ^ 4 : ℕ) : ℝ)) ^ D = (D : ℝ) ^ (400 * d) := by
      push_cast; rw [← pow_mul]; congr 1; dsimp [D]; ring
    rw [div_pow, hM3, hD4D, ← mul_div_assoc]
    have hnum : (D : ℝ) ^ (312 * d) * (21 : ℝ) ^ D ≤ (D : ℝ) ^ (362 * d) := by
      calc (D : ℝ) ^ (312 * d) * (21 : ℝ) ^ D
          ≤ (D : ℝ) ^ (312 * d) * (D : ℝ) ^ (50 * d) :=
            mul_le_mul_of_nonneg_left h21D (by positivity)
        _ = (D : ℝ) ^ (362 * d) := by rw [← pow_add]; congr 1; ring
    have hdiv_lt : (D : ℝ) ^ (362 * d) / (D : ℝ) ^ (400 * d) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h4 : (4 : ℝ) < (D : ℝ) := by exact_mod_cast (show 4 < D by omega)
      have h1 : (D : ℝ) ^ (362 * d) * 4 < (D : ℝ) ^ (362 * d) * (D : ℝ) :=
        mul_lt_mul_of_pos_left h4 (by positivity)
      have h2 : (D : ℝ) ^ (362 * d + 1) ≤ (D : ℝ) ^ (400 * d) :=
        pow_le_pow_right₀ (by exact_mod_cast hD_pos) (by omega)
      rw [← pow_succ] at h1; linarith
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_lt hdiv_lt
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by rw [hΩ_card]; positivity
  calc (Bad1.card : ℝ)
      ≤ (M : ℝ) ^ 3 * ((21 : ℝ) / ((D ^ 4 : ℕ) : ℝ)) ^ D * (Fintype.card Ω : ℝ) := by linarith
    _ < (1 / 4 : ℝ) * (Fintype.card Ω : ℝ) := mul_lt_mul_of_pos_right hratio hΩ_pos

set_option maxHeartbeats 400000 in
open Classical in
/-- Helper for Proposition 2.1 (Part B, single `(m, v, y)`): the set of center tuples failing
Condition 2 for a fixed `1 ≤ m ≤ d`, `v`, and block `y` has cardinality at most
`(2 D^{28 d} + 1)^d * exp(-D^{64 d}) * |Ω|`. -/
private lemma prop21_bad2_single {s P : ℕ} [Fact (Nat.Prime P)]
    (hs : 200 ≤ s)
    (hP_fib : (s ^ 2).factorial * ((100 * s ^ 2) ^ 16) ^ (s ^ 2) < P)
    (hP_step : 4 * (100 * s ^ 2) ^ (28 * s ^ 2) < P)
    (m : ℕ) (hm1 : 1 ≤ m) (hmd : m ≤ s ^ 2)
    (v : Fin m → Fin (100 * s ^ 2) → ℤ)
    (hli : LinearIndependent ℚ (fun i : Fin m => fun r : Fin (100 * s ^ 2) => (v i r : ℚ)))
    (hv : ∀ i r, |v i r| ≤ (((100 * s ^ 2) ^ 12 : ℕ) : ℤ))
    (y : Fin ((100 * s ^ 2) ^ (4 * s ^ 2))) :
    let d : ℕ := s ^ 2
    let D : ℕ := 100 * d
    let Y : ℕ := D ^ (4 * d)
    let S_size : ℕ := D ^ (100 * d)
    let Ω := (Fin Y × Fin S_size) → (Fin D → ZMod P)
    (((Finset.univ : Finset Ω).filter fun x =>
        ∃ xstar : Fin D → ZMod P, ∀ (j : Fin S_size) (u : Fin D → ZMod P),
          torusEuclidSq P u < ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 →
          ∃ ξ : Fin D → ℤ,
            (∃ c : Fin m → ℚ, ∀ r, (ξ r : ℚ) = ∑ i : Fin m, c i * (v i r : ℚ)) ∧
            (∀ r, |ξ r| ≤ ((D ^ 12 : ℕ) : ℤ)) ∧
            1 / 100 ≤ torusNorm1 P (torusDot ξ (x (y, j) + u - xstar))).card : ℝ) ≤
      (2 * (D : ℝ) ^ (28 * d) + 1) ^ d * Real.exp (-((D : ℝ) ^ (64 * d))) * (Fintype.card Ω : ℝ) := by
  intro d D Y S_size Ω
  classical
  have hd_ge : 40000 ≤ d := by dsimp [d]; nlinarith
  have hD_ge : 4000000 ≤ D := by dsimp [D]; omega
  have hD_pos : 0 < D := by omega
  have hP_pos : 0 < P := (Fact.out : Nat.Prime P).pos
  have hP_posR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  let M : ℕ := Y * S_size
  have hΩ_card : (Fintype.card Ω : ℝ) = ((P : ℝ) ^ D) ^ M := by
    dsimp [Ω, M]
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, ZMod.card]
    push_cast; rfl
  obtain ⟨w, hw_li, _hw_span, hw_size, hw_gen⟩ := lattice_gen (Q := D ^ 12) (pow_pos hD_pos 12) v hli hv
  -- Check `|w i r| ≤ D^13 ≤ D^16` so `card_fiber_linearMap_of_linIndep` applies!
  have hw_D13 : ∀ i r, |w i r| ≤ ((D ^ 13 : ℕ) : ℤ) := by
    intro i r
    have h1 := hw_size i r
    have h2 : (m : ℤ) * ((D ^ 12 : ℕ) : ℤ) ≤ ((D ^ 13 : ℕ) : ℤ) := by
      have hmD : m ≤ D := by omega
      have : m * D ^ 12 ≤ D * D ^ 12 := Nat.mul_le_mul_right _ hmD
      have heq : D * D ^ 12 = D ^ 13 := by ring
      exact_mod_cast (heq ▸ this)
    exact h1.trans h2
  have hP_m : m.factorial * (D ^ 13) ^ m < P := by
    have h1 : m.factorial ≤ d.factorial := Nat.factorial_le hmd
    have h2 : (D ^ 13) ^ m ≤ (D ^ 16) ^ d := by
      calc (D ^ 13) ^ m ≤ (D ^ 16) ^ m := Nat.pow_le_pow_left (Nat.pow_le_pow_right hD_pos (by omega)) m
        _ ≤ (D ^ 16) ^ d := Nat.pow_le_pow_right (pow_pos hD_pos 16) hmd
    have h3 : m.factorial * (D ^ 13) ^ m ≤ d.factorial * (D ^ 16) ^ d := Nat.mul_le_mul h1 h2
    exact lt_of_le_of_lt h3 hP_fib
  obtain ⟨_hφ_surj, hφ_fib⟩ := card_fiber_linearMap_of_linIndep (B := D ^ 13) (P := P) w hw_li hw_D13 hP_m
  let φ : (Fin D → ZMod P) →ₗ[ZMod P] (Fin m → ZMod P) :=
    { toFun := fun z i => torusDot (w i) z
      map_add' := fun a b => by ext i; exact torusDot_add_right (w i) a b
      map_smul' := fun c a => by ext i; exact torusDot_smul_right (w i) c a }
  -- Box step `step := P / D^(28 * m)`!
  let R_m : ℕ := D ^ (28 * m)
  have hRm_le : 4 * R_m < P := by
    have h1 : R_m ≤ D ^ (28 * d) := Nat.pow_le_pow_right hD_pos (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 4 h1) hP_step
  let step : ℕ := P / R_m
  have hstep1 : 1 ≤ step := Nat.div_pos (by omega) (pow_pos hD_pos _)
  have hstepP : step ≤ P := Nat.div_le_self P R_m
  have hstep_lb : (P : ℝ) / (2 * (R_m : ℝ)) ≤ (step : ℝ) := by
    have h1 : P < (step + 1) * R_m := by
      have := Nat.lt_mul_div_succ P (pow_pos hD_pos (28 * m)); rw [mul_comm] at this; exact this
    have h2 : step + 1 ≤ 2 * step := by omega
    have h3 : P ≤ 2 * step * R_m := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show P ≤ step * (2 * R_m) by linarith)
  have hstep_ub : (step : ℝ) / (P : ℝ) ≤ 1 / (R_m : ℝ) := by
    have h1 : (step : ℝ) * (R_m : ℝ) ≤ (P : ℝ) := by exact_mod_cast (Nat.div_mul_le_self P R_m)
    rw [div_le_div_iff₀ hP_posR (by positivity)]; linarith
  obtain ⟨B1, hB1_card, hB1_cov, hB1_diff⟩ := exists_box_cover_ZMod (P := P) hstep1 hstepP
  let Q_m : ℕ := P / step + 1
  -- Construct well-separated shift set `U ⊆ (ZMod P)^D`!
  -- For `m = 1`: `A_m = 1` (`U = {0}`); for `m ≥ 2`: `A_m = D^{28 * m - 35}`!
  let A_m : ℕ := if m = 1 then 1 else D ^ (28 * m - 35)
  let uMap : (Fin m → Fin A_m) → (Fin D → ZMod P) := fun a r =>
    ((step : ℤ) * (∑ i : Fin m, (a i : ℤ) * w i r) : ZMod P)
  have hu_ball : ∀ a : Fin m → Fin A_m,
      torusEuclidSq P (uMap a) < ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 := by
    intro a
    by_cases hm_eq1 : m = 1
    · have hAm1 : A_m = 1 := by simp [A_m, hm_eq1]
      have hu0 : ∀ r : Fin D, uMap a r = 0 := by
        intro r; dsimp [uMap]
        have ha0 : ∀ i : Fin m, (a i).val = 0 := by
          intro i; have := (a i).isLt; omega
        simp [ha0]
      dsimp [torusEuclidSq]
      simp_rw [hu0, torusNorm1_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
      positivity
    · have hm2 : 2 ≤ m := by omega
      have hAm_eq : A_m = D ^ (28 * m - 35) := by simp [A_m, hm_eq1]
      have hη_le : ∀ r : Fin D, |∑ i : Fin m, ((a i).val : ℤ) * w i r| ≤ ((D ^ (28 * m - 21) : ℕ) : ℤ) := by
        intro r
        calc |∑ i : Fin m, ((a i).val : ℤ) * w i r|
            ≤ ∑ i : Fin m, |((a i).val : ℤ) * w i r| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin m, ((A_m : ℤ) * ((D ^ 13 : ℕ) : ℤ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
              exact mul_le_mul (by exact_mod_cast le_of_lt (a i).isLt) (hw_D13 i r) (abs_nonneg _) (Nat.cast_nonneg _)
          _ = (m : ℤ) * ((A_m : ℤ) * ((D ^ 13 : ℕ) : ℤ)) := by simp
          _ ≤ ((D ^ (28 * m - 21) : ℕ) : ℤ) := by
              rw [hAm_eq]
              have h1 : m * (D ^ (28 * m - 35) * D ^ 13) ≤ D * (D ^ (28 * m - 35) * D ^ 13) :=
                Nat.mul_le_mul_right _ (by omega)
              have h2 : D * (D ^ (28 * m - 35) * D ^ 13) = D ^ (28 * m - 21) := by
                rw [← pow_add, ← pow_succ']; congr 1; omega
              exact_mod_cast (h2 ▸ h1)
      have hcoord_le : ∀ r : Fin D, torusNorm1 P (uMap a r) ≤ 1 / ((D ^ 6 : ℕ) : ℝ) := by
        intro r
        have h1 : torusNorm1 P (uMap a r) ≤
            |((step : ℤ) * ∑ i : Fin m, ((a i).val : ℤ) * w i r : ℝ)| / (P : ℝ) := by
          simpa [uMap] using torusNorm1_le_of_int (P := P) ((step : ℤ) * ∑ i : Fin m, ((a i).val : ℤ) * w i r)
        have h2 : |((step : ℤ) * ∑ i : Fin m, ((a i).val : ℤ) * w i r : ℝ)| ≤
            (step : ℝ) * ((D ^ (28 * m - 21) : ℕ) : ℝ) := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hη_le r) (Nat.cast_nonneg _)
        calc torusNorm1 P (uMap a r)
            ≤ ((step : ℝ) * ((D ^ (28 * m - 21) : ℕ) : ℝ)) / (P : ℝ) :=
              h1.trans (div_le_div_of_nonneg_right h2 (le_of_lt hP_posR))
          _ = ((step : ℝ) / (P : ℝ)) * ((D ^ (28 * m - 21) : ℕ) : ℝ) := by ring
          _ ≤ (1 / (R_m : ℝ)) * ((D ^ (28 * m - 21) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hstep_ub (by positivity)
          _ ≤ 1 / ((D ^ 6 : ℕ) : ℝ) := by
              rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
              have hpow : D ^ (28 * m - 21) * D ^ 6 ≤ D ^ (28 * m) := by
                rw [← pow_add]; exact Nat.pow_le_pow_right hD_pos (by omega)
              dsimp [R_m]; exact_mod_cast (by linarith : D ^ (28 * m - 21) * D ^ 6 ≤ 1 * D ^ (28 * m))
      dsimp [torusEuclidSq]
      calc ∑ r : Fin D, (torusNorm1 P (uMap a r)) ^ 2
          ≤ ∑ _r : Fin D, (1 / ((D ^ 6 : ℕ) : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun r _ => pow_le_pow_left₀ (torusNorm1_nonneg _ _) (hcoord_le r) 2
        _ = (D : ℝ) / ((D ^ 6 : ℕ) : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ < ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 := by
            rw [div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
            have h1 : D * (10 * D ^ 4) ^ 2 < (D ^ 6) ^ 2 := by
              have heq1 : D * (10 * D ^ 4) ^ 2 = 100 * D ^ 9 := by ring
              have heq2 : (D ^ 6) ^ 2 = D ^ 12 := by ring
              rw [heq1, heq2]
              have h100 : 100 < D ^ 3 :=
                lt_of_lt_of_le (by omega : 100 < D) (Nat.le_self_pow (by omega) D)
              have hmul : 100 * D ^ 9 < D ^ 3 * D ^ 9 := Nat.mul_lt_mul_of_pos_right h100 (pow_pos hD_pos 9)
              have hadd : D ^ 3 * D ^ 9 = D ^ 12 := by ring
              omega
            exact_mod_cast (by linarith : D * (10 * D ^ 4) ^ 2 < 1 * (D ^ 6) ^ 2)
  have hsep : ∀ a₁ a₂ : Fin m → Fin A_m, a₁ ≠ a₂ →
      ∃ i : Fin m, (step : ℤ) ≤ |balRep P (φ (uMap a₁ - uMap a₂) i)| := by
    intro a₁ a₂ hne
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1' : m = 1 := by omega
      have hAm1 : A_m = 1 := by simp [A_m, hm1']
      apply hne; ext i
      have h1 := (a₁ i).isLt; have h2 := (a₂ i).isLt; omega
    have hAm_eq : A_m = D ^ (28 * m - 35) := by simp [A_m, (show m ≠ 1 by omega)]
    -- Let `η := ∑_k (a₁ k - a₂ k) w_k ∈ (span_ℚ w) ∩ ℤ^D`; since `a₁ ≠ a₂` and `w` is lin indep, `η ≠ 0`!
    let η : Fin D → ℤ := fun r => ∑ k : Fin m, (((a₁ k).val : ℤ) - ((a₂ k).val : ℤ)) * w k r
    have hη_ne : ∃ r : Fin D, η r ≠ 0 := by
      by_contra hall; push Not at hall
      have hlin : ∑ k : Fin m, ((((a₁ k).val : ℤ) - ((a₂ k).val : ℤ) : ℤ) : ℚ) •
          (fun r : Fin D => (w k r : ℚ)) = 0 := by
        ext r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have := hall r; dsimp [η] at this
        exact_mod_cast this
      have h0 := (Fintype.linearIndependent_iff.mp hw_li) _ hlin
      apply hne; ext k
      have hk : ((((a₁ k).val : ℤ) - ((a₂ k).val : ℤ) : ℤ) : ℚ) = 0 := h0 k
      have hkZ : ((a₁ k).val : ℤ) - ((a₂ k).val : ℤ) = 0 := by exact_mod_cast hk
      omega
    -- Since `η ≠ 0` and `η = ∑ c_k w_k`, `∑_r (η r)^2 > 0`, so `∃ i : Fin m, ∑_r w i r * η r ≠ 0`!
    have hdot_ne : ∃ i : Fin m, ∑ r : Fin D, w i r * η r ≠ 0 := by
      by_contra hall; push Not at hall
      have hsum0 : ∑ r : Fin D, (η r) ^ 2 = 0 := by
        calc ∑ r : Fin D, (η r) ^ 2
            = ∑ r : Fin D, (∑ k : Fin m, (((a₁ k).val : ℤ) - ((a₂ k).val : ℤ)) * w k r) * η r :=
              Finset.sum_congr rfl fun r _ => by dsimp [η]; ring
          _ = ∑ k : Fin m, (((a₁ k).val : ℤ) - ((a₂ k).val : ℤ)) * ∑ r : Fin D, w k r * η r := by
              simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
          _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hall k, mul_zero]
      obtain ⟨r₀, hr₀⟩ := hη_ne
      have hpos : (0 : ℤ) < ∑ r : Fin D, (η r) ^ 2 := by
        refine lt_of_lt_of_le (sq_pos_of_ne_zero hr₀) ?_
        exact Finset.single_le_sum (fun r _ => sq_nonneg (η r)) (Finset.mem_univ r₀)
      omega
    obtain ⟨i, hi_ne⟩ := hdot_ne
    refine ⟨i, ?_⟩
    -- Bound `|∑_r w i r * η r| ≤ 2 * D * D^13 * (m * A_m * D^13) < R_m / 2` so `2 * step * |dot| < P`!
    have hη_abs : ∀ r : Fin D, |η r| ≤ 2 * ((D ^ (28 * m - 21) : ℕ) : ℤ) := by
      intro r
      calc |η r| ≤ ∑ k : Fin m, |(((a₁ k).val : ℤ) - ((a₂ k).val : ℤ)) * w k r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin m, ((A_m : ℤ) * ((D ^ 13 : ℕ) : ℤ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            have hdiff : |((a₁ k).val : ℤ) - ((a₂ k).val : ℤ)| ≤ (A_m : ℤ) := by
              have h1 := (a₁ k).isLt; have h2 := (a₂ k).isLt; rw [abs_le]; constructor <;> omega
            exact mul_le_mul hdiff (hw_D13 k r) (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (m : ℤ) * ((A_m : ℤ) * ((D ^ 13 : ℕ) : ℤ)) := by simp
        _ ≤ 2 * ((D ^ (28 * m - 21) : ℕ) : ℤ) := by
            rw [hAm_eq]
            have h1 : m * (D ^ (28 * m - 35) * D ^ 13) ≤ D * (D ^ (28 * m - 35) * D ^ 13) :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : D * (D ^ (28 * m - 35) * D ^ 13) = D ^ (28 * m - 21) := by
              rw [← pow_add, ← pow_succ']; congr 1; omega
            have : m * (D ^ (28 * m - 35) * D ^ 13) ≤ 2 * D ^ (28 * m - 21) := by omega
            exact_mod_cast this
    let dotZ : ℤ := ∑ r : Fin D, w i r * η r
    have hdot_le : |dotZ| ≤ 2 * ((D ^ (28 * m - 7) : ℕ) : ℤ) := by
      calc |dotZ| ≤ ∑ r : Fin D, |w i r * η r| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin D, (((D ^ 13 : ℕ) : ℤ) * (2 * ((D ^ (28 * m - 21) : ℕ) : ℤ))) := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hw_D13 i r) (hη_abs r) (abs_nonneg _) (by positivity)
        _ = (D : ℤ) * (((D ^ 13 : ℕ) : ℤ) * (2 * ((D ^ (28 * m - 21) : ℕ) : ℤ))) := by simp
        _ = 2 * ((D ^ (28 * m - 7) : ℕ) : ℤ) := by
            have : D * (D ^ 13 * (2 * D ^ (28 * m - 21))) = 2 * D ^ (28 * m - 7) := by
              have h1 : D * D ^ 13 * D ^ (28 * m - 21) = D ^ (28 * m - 7) := by
                rw [← pow_succ', ← pow_add]; congr 1; omega
              linarith
            exact_mod_cast this
    have h2ltP : 2 * |(step : ℤ) * dotZ| < (P : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hstepR : (step : ℤ) * (R_m : ℤ) ≤ (P : ℤ) := by exact_mod_cast (Nat.div_mul_le_self P R_m)
      have h4 : 4 * ((D ^ (28 * m - 7) : ℕ) : ℤ) < (R_m : ℤ) := by
        have : 4 < D ^ 7 := by
          have : 4 < D := by omega
          exact lt_of_lt_of_le this (Nat.le_self_pow (by omega) D)
        have hmul : 4 * D ^ (28 * m - 7) < D ^ 7 * D ^ (28 * m - 7) :=
          Nat.mul_lt_mul_of_pos_right this (pow_pos hD_pos _)
        have heq : D ^ 7 * D ^ (28 * m - 7) = R_m := by
          dsimp [R_m]; rw [← pow_add]; congr 1; omega
        exact_mod_cast (heq ▸ hmul)
      have hstep_pos : (0 : ℤ) < (step : ℤ) := by exact_mod_cast hstep1
      nlinarith
    have hφ_eq : φ (uMap a₁ - uMap a₂) i = (((step : ℤ) * dotZ : ℤ) : ZMod P) := by
      change torusDot (w i) (uMap a₁ - uMap a₂) = _
      dsimp [torusDot, uMap, dotZ, η]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsub : ∑ k : Fin m, (((a₁ k).val : ZMod P) * (w k r : ZMod P)) -
            ∑ k : Fin m, (((a₂ k).val : ZMod P) * (w k r : ZMod P)) =
          ∑ k : Fin m, (((a₁ k).val : ZMod P) - ((a₂ k).val : ZMod P)) * (w k r : ZMod P) := by
        symm
        calc ∑ k : Fin m, (((a₁ k).val : ZMod P) - ((a₂ k).val : ZMod P)) * (w k r : ZMod P)
            = ∑ k : Fin m, ((((a₁ k).val : ZMod P) * (w k r : ZMod P)) - (((a₂ k).val : ZMod P) * (w k r : ZMod P))) :=
              Finset.sum_congr rfl fun k _ => sub_mul _ _ _
          _ = ∑ k : Fin m, (((a₁ k).val : ZMod P) * (w k r : ZMod P)) -
              ∑ k : Fin m, (((a₂ k).val : ZMod P) * (w k r : ZMod P)) := Finset.sum_sub_distrib _ _
      rw [← mul_sub, hsub]; ring
    rw [hφ_eq, balRep_intCast h2ltP, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hdot1 : (1 : ℤ) ≤ |dotZ| := Int.one_le_abs hi_ne
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hdot1
  -- For each box `q : Fin m → Fin Q_m`, define `MissBox q := {x : Ω | ∀ j : Fin S_size, ∀ a, φ (x (y, j) + uMap a) ∉ boxM q}`!
  let boxM (q : Fin m → Fin Q_m) : Finset (Fin m → ZMod P) := Fintype.piFinset (fun i => B1 (q i))
  have hcover_bad : (Finset.univ : Finset Ω).filter (fun x =>
      ∃ xstar : Fin D → ZMod P, ∀ (j : Fin S_size) (u : Fin D → ZMod P),
        torusEuclidSq P u < ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 →
        ∃ ξ : Fin D → ℤ,
          (∃ c : Fin m → ℚ, ∀ r, (ξ r : ℚ) = ∑ i : Fin m, c i * (v i r : ℚ)) ∧
          (∀ r, |ξ r| ≤ ((D ^ 12 : ℕ) : ℤ)) ∧
          1 / 100 ≤ torusNorm1 P (torusDot ξ (x (y, j) + u - xstar))) ⊆
      (Finset.univ : Finset (Fin m → Fin Q_m)).biUnion (fun q =>
        (Finset.univ : Finset Ω).filter fun x =>
          ∀ (j : Fin S_size) (a : Fin m → Fin A_m), φ (x (y, j) + uMap a) ∉ boxM q) := by
    intro x hx
    obtain ⟨xstar, hxstar⟩ := (Finset.mem_filter.mp hx).2
    -- Pick box `q` containing `φ xstar`!
    have hq_ex : ∀ i : Fin m, ∃ q_i : Fin Q_m, φ xstar i ∈ B1 q_i := fun i => hB1_cov (φ xstar i)
    let q : Fin m → Fin Q_m := fun i => Classical.choose (hq_ex i)
    have hq_mem : φ xstar ∈ boxM q :=
      Fintype.mem_piFinset.mpr fun i => Classical.choose_spec (hq_ex i)
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun j a hmem => ?_⟩⟩
    obtain ⟨ξ, hξ_span, hξ_le, hξ_ge⟩ := hxstar j (uMap a) (hu_ball a)
    obtain ⟨n, hn_eq, hn_le⟩ := hw_gen ξ hξ_span hξ_le
    -- Since `φ (x (y, j) + uMap a)` and `φ xstar` are BOTH in `boxM q`, each coordinate differs by `< step / P ≤ 1 / R_m`!
    have hdot_w : ∀ i : Fin m, torusNorm1 P (torusDot (w i) (x (y, j) + uMap a - xstar)) ≤ 1 / (R_m : ℝ) := by
      intro i
      have h1 : torusDot (w i) (x (y, j) + uMap a - xstar) = φ (x (y, j) + uMap a) i - φ xstar i :=
        torusDot_sub_right (w i) _ _
      rw [h1]
      have hlt_step := hB1_diff (q i) _ (Fintype.mem_piFinset.mp hmem i) _ (Fintype.mem_piFinset.mp hq_mem i)
      have hlt_R : |(balRep P (φ (x (y, j) + uMap a) i - φ xstar i) : ℝ)| ≤ (step : ℝ) := by
        exact_mod_cast le_of_lt hlt_step
      calc torusNorm1 P (φ (x (y, j) + uMap a) i - φ xstar i)
          ≤ (step : ℝ) / (P : ℝ) := div_le_div_of_nonneg_right hlt_R (le_of_lt hP_posR)
        _ ≤ 1 / (R_m : ℝ) := hstep_ub
    -- Triangle inequality for `ξ = ∑ n_i w_i`:
    have hdot_ξ : torusNorm1 P (torusDot ξ (x (y, j) + uMap a - xstar)) < 1 / 100 := by
      have hξ_dot : torusDot ξ (x (y, j) + uMap a - xstar) =
          ∑ i : Fin m, (n i : ZMod P) * torusDot (w i) (x (y, j) + uMap a - xstar) := by
        dsimp [torusDot]
        have hterm : ∀ r : Fin D, (ξ r : ZMod P) * (x (y, j) r + uMap a r - xstar r) =
            ∑ i : Fin m, (n i : ZMod P) * ((w i r : ZMod P) * (x (y, j) r + uMap a r - xstar r)) := by
          intro r; rw [hn_eq r, Int.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [Int.cast_mul]; ring
        rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hsum_tri : ∀ (s_f : Finset (Fin m)) (g : Fin m → ZMod P),
          torusNorm1 P (∑ i ∈ s_f, g i) ≤ ∑ i ∈ s_f, torusNorm1 P (g i) := by
        intro s_f g
        induction s_f using Finset.induction_on with
        | empty => simp [torusNorm1_zero]
        | insert k sf hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk]
          exact (torusNorm1_add_le _ _).trans (add_le_add le_rfl ih)
      have hni_le_D14 : ∀ i : Fin m, |(n i : ℝ)| ≤ ((D ^ (14 * m) : ℕ) : ℝ) := by
        intro i
        have h1 := hn_le i
        have h2 : m.factorial * (m * D ^ 12) ^ m ≤ D ^ (14 * m) := by
          have hf : m.factorial ≤ m ^ m := Nat.factorial_le_pow m
          have hmD : m ≤ D := by omega
          calc m.factorial * (m * D ^ 12) ^ m
              ≤ m ^ m * (D * D ^ 12) ^ m := Nat.mul_le_mul hf (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hmD) m)
            _ ≤ D ^ m * (D ^ 13) ^ m := Nat.mul_le_mul (Nat.pow_le_pow_left hmD m) (by rw [← pow_succ'])
            _ = D ^ (14 * m) := by rw [← pow_mul, ← pow_add]; congr 1; ring
        have h3 : |n i| ≤ ((D ^ (14 * m) : ℕ) : ℤ) := h1.trans (by exact_mod_cast h2)
        exact_mod_cast h3
      calc torusNorm1 P (torusDot ξ (x (y, j) + uMap a - xstar))
          ≤ ∑ i : Fin m, torusNorm1 P ((n i : ZMod P) * torusDot (w i) (x (y, j) + uMap a - xstar)) :=
            hξ_dot ▸ hsum_tri Finset.univ _
        _ ≤ ∑ i : Fin m, |(n i : ℝ)| * torusNorm1 P (torusDot (w i) (x (y, j) + uMap a - xstar)) :=
            Finset.sum_le_sum fun i _ => torusNorm1_int_mul_le (n i) _
        _ ≤ ∑ _i : Fin m, (((D ^ (14 * m) : ℕ) : ℝ) * (1 / (R_m : ℝ))) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul (hni_le_D14 i) (hdot_w i) (torusNorm1_nonneg _ _) (by positivity)
        _ = (m : ℝ) * ((D ^ (14 * m) : ℕ) : ℝ) / (R_m : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ < 1 / 100 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            have h1 : 100 * m * D ^ (14 * m) < D ^ (28 * m) := by
              have h100m : 100 * m < D ^ (14 * m) := by
                have h1 : 100 * m ≤ D := by dsimp [D]; omega
                have h2 : D < D ^ 2 := by nlinarith
                have h3 : D ^ 2 ≤ D ^ (14 * m) := Nat.pow_le_pow_right hD_pos (by omega)
                omega
              have hmul := Nat.mul_lt_mul_of_pos_right h100m (pow_pos hD_pos (14 * m))
              have heq : D ^ (14 * m) * D ^ (14 * m) = D ^ (28 * m) := by rw [← pow_add]; congr 1; ring
              linarith
            dsimp [R_m]; exact_mod_cast (by linarith : m * D ^ (14 * m) * 100 < 1 * D ^ (28 * m))
    linarith
  -- For each fixed box `q`, bound `#MissBox q`:
  have hmiss_q : ∀ q : Fin m → Fin Q_m,
      (((Finset.univ : Finset Ω).filter fun x =>
          ∀ (j : Fin S_size) (a : Fin m → Fin A_m), φ (x (y, j) + uMap a) ∉ boxM q).card : ℝ) ≤
        Real.exp (-((D : ℝ) ^ (64 * d))) * (Fintype.card Ω : ℝ) := by
    intro q
    let Good1 : Finset (Fin D → ZMod P) := (Finset.univ : Finset (Fin D → ZMod P)).filter
      (fun z => ∃ a : Fin m → Fin A_m, φ (z + uMap a) ∈ boxM q)
    let Bad1z : Finset (Fin D → ZMod P) := (Finset.univ : Finset (Fin D → ZMod P)).filter
      (fun z => ∀ a : Fin m → Fin A_m, φ (z + uMap a) ∉ boxM q)
    -- Exact size of `Good1`: `A_m^m * step^m * P^{D - m}` (pairwise disjoint over `a`)!
    have hGood1_card : Good1.card = A_m ^ m * step ^ m * P ^ (D - m) := by
      have hEqU : Good1 = (Finset.univ : Finset (Fin m → Fin A_m)).biUnion
          (fun a => (Finset.univ : Finset (Fin D → ZMod P)).filter (fun z => φ (z + uMap a) ∈ boxM q)) := by
        ext z; simp [Good1]
      have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m → Fin A_m)) : Set (Fin m → Fin A_m))
          (fun a => (Finset.univ : Finset (Fin D → ZMod P)).filter (fun z => φ (z + uMap a) ∈ boxM q)) := by
        intro a₁ _ a₂ _ hne
        dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        rw [Finset.mem_filter] at hz₁ hz₂
        obtain ⟨i, hi⟩ := hsep a₁ a₂ hne
        have hdiff_eq : φ (uMap a₁ - uMap a₂) i = φ (z + uMap a₁) i - φ (z + uMap a₂) i := by
          have : uMap a₁ - uMap a₂ = (z + uMap a₁) - (z + uMap a₂) := by abel
          rw [this, map_sub]; rfl
        have hlt := hB1_diff (q i) _ (Fintype.mem_piFinset.mp hz₁.2 i) _ (Fintype.mem_piFinset.mp hz₂.2 i)
        rw [hdiff_eq] at hi; omega
      have hcard_a : ∀ a : Fin m → Fin A_m,
          ((Finset.univ : Finset (Fin D → ZMod P)).filter (fun z => φ (z + uMap a) ∈ boxM q)).card =
            step ^ m * P ^ (D - m) := by
        intro a
        have hsh : ((Finset.univ : Finset (Fin D → ZMod P)).filter (fun z => φ (z + uMap a) ∈ boxM q)).card =
            ((Finset.univ : Finset (Fin D → ZMod P)).filter (fun z => φ z ∈ boxM q)).card := by
          refine Finset.card_bij (fun z _ => z + uMap a) ?_ ?_ ?_
          · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
          · intro z₁ _ z₂ _ h; exact add_right_cancel h
          · intro w hw; exact ⟨w - uMap a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [sub_add_cancel] using (Finset.mem_filter.mp hw).2⟩, sub_add_cancel w _⟩
        rw [hsh]
        have hfib := Finset.card_eq_sum_card_fiberwise (f := fun z => φ z)
          (s := (Finset.univ : Finset (Fin D → ZMod P)).filter (fun z => φ z ∈ boxM q))
          (t := boxM q) (fun z hz => by rw [Finset.mem_coe]; exact (Finset.mem_filter.mp hz).2)
        rw [hfib]
        have hterm : ∀ y' ∈ boxM q,
            (((Finset.univ : Finset (Fin D → ZMod P)).filter (fun z => φ z ∈ boxM q)).filter
              (fun z => φ z = y')).card = P ^ (D - m) := by
          intro y' hy'
          have heq_f : ((Finset.univ : Finset (Fin D → ZMod P)).filter (fun z => φ z ∈ boxM q)).filter
              (fun z => φ z = y') =
              (Finset.univ : Finset (Fin D → ZMod P)).filter (fun z => φ z = y') := by
            ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hy', h⟩⟩
          rw [heq_f]; exact hφ_fib y'
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
        have hbox_card : (boxM q).card = step ^ m := by
          dsimp [boxM]; rw [Fintype.card_piFinset]
          calc ∏ i : Fin m, (B1 (q i)).card = ∏ _i : Fin m, step := Finset.prod_congr rfl fun i _ => hB1_card (q i)
            _ = step ^ m := by simp
        rw [hbox_card]
      rw [hEqU, Finset.card_biUnion hpw, Finset.sum_congr rfl fun a _ => hcard_a a,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        smul_eq_mul, mul_assoc]
    -- Independent product cardinality for `MissBox q`: `Bad1z.card ^ S_size * (P^D)^{M - S_size}`!
    have hMiss_card : ((Finset.univ : Finset Ω).filter fun x =>
          ∀ (j : Fin S_size) (a : Fin m → Fin A_m), φ (x (y, j) + uMap a) ∉ boxM q).card =
        Bad1z.card ^ S_size * (P ^ D) ^ (M - S_size) := by
      let Rest := {p : Fin Y × Fin S_size // p.1 ≠ y}
      have hbij : ((Finset.univ : Finset Ω).filter fun x =>
            ∀ (j : Fin S_size) (a : Fin m → Fin A_m), φ (x (y, j) + uMap a) ∉ boxM q).card =
          ((Fintype.piFinset (fun _ : Fin S_size => Bad1z)) ×ˢ
            (Finset.univ : Finset (Rest → (Fin D → ZMod P)))).card := by
        refine Finset.card_bij (fun x _ => (fun j => x (y, j), fun p => x p.val)) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx
          exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2 j⟩, Finset.mem_univ _⟩
        · intro x₁ _ x₂ _ heq
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          ext ⟨y', j'⟩ r
          by_cases hy' : y' = y
          · subst hy'; exact congrFun (congrFun h1 j') r
          · exact congrFun (congrFun h2 ⟨(y', j'), hy'⟩) r
        · intro ⟨f, g⟩ hfg
          rw [Finset.mem_product, Fintype.mem_piFinset] at hfg
          let x : Ω := fun p => if h : p.1 = y then f p.2 else g ⟨p, h⟩
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, ?_⟩
          · have : x (y, j) = f j := by simp [x]
            rw [this]; exact (Finset.mem_filter.mp (hfg.1 j)).2
          · ext
            · simp [x]
            · rename_i p _; simp [x, p.property]
      rw [hbij, Finset.card_product, Fintype.card_piFinset_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have hRest_card : Fintype.card Rest = M - S_size := by
        have htot : Fintype.card (Fin Y × Fin S_size) = M := by simp [M]
        have hcomp : Fintype.card {p : Fin Y × Fin S_size // p.1 = y} = S_size := by
          have heq : Fintype.card {p : Fin Y × Fin S_size // p.1 = y} = Fintype.card (Fin S_size) :=
            Fintype.card_congr
              { toFun := fun p => p.val.2
                invFun := fun j => ⟨(y, j), rfl⟩
                left_inv := fun ⟨⟨y', j⟩, hy'⟩ => by subst hy'; rfl
                right_inv := fun _ => rfl }
          simpa using heq
        have hcompl := Fintype.card_subtype_compl (fun p : Fin Y × Fin S_size => p.1 = y)
        change Fintype.card {p : Fin Y × Fin S_size // ¬ p.1 = y} = M - S_size
        rw [hcompl, htot, hcomp]
      rw [hRest_card]
    -- Lower bound `Good1.card / P^D ≥ 1 / D^{36 d}`!
    have hGood_lb : (P : ℝ) ^ D / ((D : ℝ) ^ (36 * d)) ≤ (Good1.card : ℝ) := by
      rw [hGood1_card]; push_cast
      have hmD : m ≤ D := by omega
      have hpow_P : (P : ℝ) ^ D = (P : ℝ) ^ m * (P : ℝ) ^ (D - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmD]
      have hstep_m : ((P : ℝ) / (2 * (R_m : ℝ))) ^ m ≤ (step : ℝ) ^ m :=
        pow_le_pow_left₀ (by positivity) hstep_lb m
      have hAm_lb : ((A_m : ℝ) ^ m) * ((1 / (2 * (R_m : ℝ))) ^ m) ≥ 1 / ((D : ℝ) ^ (36 * d)) := by
        by_cases hm_eq1 : m = 1
        · have hAm1 : (A_m : ℝ) = 1 := by
            have : A_m = 1 := by simp [A_m, hm_eq1]
            exact_mod_cast this
          rw [hm_eq1]; simp only [pow_one, one_div]
          rw [hAm1, one_mul]
          refine inv_anti₀ (by positivity) ?_
          have h1 : 2 * D ^ 28 ≤ D ^ (36 * d) := by
            have h2 : 2 ≤ D := by omega
            calc 2 * D ^ 28 ≤ D * D ^ 28 := Nat.mul_le_mul_right _ h2
              _ = D ^ 29 := by ring
              _ ≤ D ^ (36 * d) := Nat.pow_le_pow_right hD_pos (by omega)
          dsimp [R_m]; rw [hm_eq1]; exact_mod_cast (by simpa using h1)
        · have hm2 : 2 ≤ m := by omega
          have hAm_eq : A_m = D ^ (28 * m - 35) := by simp [A_m, hm_eq1]
          have h2_le_D : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 2 ≤ D by omega)
          have h2Rm : (2 * (R_m : ℝ)) ^ m ≤ (D : ℝ) ^ (28 * m * m + m) := by
            rw [mul_pow]
            have hR : (R_m : ℝ) ^ m = (D : ℝ) ^ (28 * m * m) := by
              dsimp [R_m]; push_cast; rw [← pow_mul]
            rw [hR, mul_comm, pow_add]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2_le_D m) (by positivity)
          have hA_eqR : (A_m : ℝ) ^ m = (D : ℝ) ^ ((28 * m - 35) * m) := by
            rw [hAm_eq]; push_cast; rw [← pow_mul]
          rw [hA_eqR, one_div_pow, mul_one_div, ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : (2 * (R_m : ℝ)) ^ m ≤ (D : ℝ) ^ ((28 * m - 35) * m) * (D : ℝ) ^ (36 * d) := by
            refine h2Rm.trans ?_
            rw [← pow_add]
            refine pow_le_pow_right₀ (by exact_mod_cast hD_pos) ?_
            have h35 : 35 * m ≤ 28 * m * m := by nlinarith
            have hsub : (28 * m - 35) * m = 28 * m * m - 35 * m := Nat.mul_sub_right_distrib _ _ _
            omega
          linarith
      calc (P : ℝ) ^ D / (D : ℝ) ^ (36 * d)
          = (P : ℝ) ^ m * (1 / (D : ℝ) ^ (36 * d)) * (P : ℝ) ^ (D - m) := by rw [hpow_P]; ring
        _ ≤ (P : ℝ) ^ m * ((A_m : ℝ) ^ m * (1 / (2 * (R_m : ℝ))) ^ m) * (P : ℝ) ^ (D - m) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAm_lb (by positivity)) (by positivity)
        _ = (A_m : ℝ) ^ m * ((P : ℝ) / (2 * (R_m : ℝ))) ^ m * (P : ℝ) ^ (D - m) := by
            rw [div_pow, div_pow, one_pow]; ring
        _ ≤ (A_m : ℝ) ^ m * (step : ℝ) ^ m * (P : ℝ) ^ (D - m) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep_m (by positivity)) (by positivity)
    have hBad1z_eq : (Bad1z.card : ℝ) = (P : ℝ) ^ D - (Good1.card : ℝ) := by
      have hadd : Bad1z.card + Good1.card = P ^ D := by
        have hdisj : Disjoint Bad1z Good1 := by
          rw [Finset.disjoint_left]; intro z h1 h2
          obtain ⟨a, ha⟩ := (Finset.mem_filter.mp h2).2
          exact (Finset.mem_filter.mp h1).2 a ha
        have hunion : Bad1z ∪ Good1 = Finset.univ := by
          ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Bad1z, Good1]
          by_cases h : ∃ a, φ (z + uMap a) ∈ boxM q
          · exact Or.inr h
          · push Not at h; exact Or.inl h
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
          ZMod.card, Fintype.card_fin]
      have hcast : (Bad1z.card : ℝ) + (Good1.card : ℝ) = (P : ℝ) ^ D := by exact_mod_cast hadd
      linarith
    have hGood_le_PD : (Good1.card : ℝ) ≤ (P : ℝ) ^ D := by
      have : Good1.card ≤ P ^ D := by
        calc Good1.card ≤ (Finset.univ : Finset (Fin D → ZMod P)).card := Finset.card_filter_le _ _
          _ = P ^ D := by simp
      exact_mod_cast this
    have hPD_pos : (0 : ℝ) < (P : ℝ) ^ D := pow_pos hP_posR D
    have hBad1z_pow : (Bad1z.card : ℝ) ^ S_size ≤
        ((P : ℝ) ^ D) ^ S_size * Real.exp (-((D : ℝ) ^ (64 * d))) := by
      rw [hBad1z_eq]
      refine (sub_pow_le_mul_exp hPD_pos (Nat.cast_nonneg _) hGood_le_PD S_size).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (le_of_lt hPD_pos) S_size)
      have hS_eq : (S_size : ℝ) = (D : ℝ) ^ (100 * d) := by dsimp [S_size]; push_cast; rfl
      have hratio_ge : (D : ℝ) ^ (64 * d) ≤ (Good1.card : ℝ) * (S_size : ℝ) / (P : ℝ) ^ D := by
        rw [le_div_iff₀ hPD_pos, hS_eq]
        calc (D : ℝ) ^ (64 * d) * (P : ℝ) ^ D
            = ((P : ℝ) ^ D / (D : ℝ) ^ (36 * d)) * (D : ℝ) ^ (100 * d) := by
              have hpow : (D : ℝ) ^ (100 * d) = (D : ℝ) ^ (64 * d) * (D : ℝ) ^ (36 * d) := by
                rw [← pow_add]; congr 1; ring
              rw [hpow]; field_simp
          _ ≤ (Good1.card : ℝ) * (D : ℝ) ^ (100 * d) :=
              mul_le_mul_of_nonneg_right hGood_lb (pow_nonneg (Nat.cast_nonneg D) _)
      exact neg_le_neg hratio_ge
    have hSM_le : S_size ≤ M := by
      dsimp [M]; exact Nat.le_mul_of_pos_left S_size (pow_pos hD_pos _)
    rw [hMiss_card, hΩ_card]; push_cast
    calc (Bad1z.card : ℝ) ^ S_size * ((P : ℝ) ^ D) ^ (M - S_size)
        ≤ (((P : ℝ) ^ D) ^ S_size * Real.exp (-((D : ℝ) ^ (64 * d)))) * ((P : ℝ) ^ D) ^ (M - S_size) :=
          mul_le_mul_of_nonneg_right hBad1z_pow (pow_nonneg (le_of_lt hPD_pos) _)
      _ = Real.exp (-((D : ℝ) ^ (64 * d))) * (((P : ℝ) ^ D) ^ S_size * ((P : ℝ) ^ D) ^ (M - S_size)) := by ring
      _ = Real.exp (-((D : ℝ) ^ (64 * d))) * ((P : ℝ) ^ D) ^ M := by
          rw [← pow_add, Nat.add_sub_of_le hSM_le]
  -- Union bound over all `Q_m^m ≤ (2 * D^{28 d} + 1)^d` boxes `q`!
  have hQm_le : Q_m ≤ 2 * D ^ (28 * d) + 1 := by
    have h1 : P / step ≤ 2 * R_m := by
      have hstep_pos : (0 : ℝ) < (step : ℝ) := by exact_mod_cast hstep1
      have hdiv : ((P / step : ℕ) : ℝ) ≤ (P : ℝ) / (step : ℝ) := Nat.cast_div_le
      have hle2R : (P : ℝ) / (step : ℝ) ≤ 2 * (R_m : ℝ) := by
        rw [div_le_iff₀ hstep_pos]
        have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (R_m : ℝ))).mp hstep_lb
        rwa [mul_comm]
      exact_mod_cast (hdiv.trans hle2R)
    have hRm_leD : R_m ≤ D ^ (28 * d) := Nat.pow_le_pow_right hD_pos (by omega)
    exact Nat.add_le_add_right (h1.trans (Nat.mul_le_mul_left 2 hRm_leD)) 1
  have hcard_all : (((Finset.univ : Finset Ω).filter fun x =>
        ∃ xstar : Fin D → ZMod P, ∀ (j : Fin S_size) (u : Fin D → ZMod P),
          torusEuclidSq P u < ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 →
          ∃ ξ : Fin D → ℤ,
            (∃ c : Fin m → ℚ, ∀ r, (ξ r : ℚ) = ∑ i : Fin m, c i * (v i r : ℚ)) ∧
            (∀ r, |ξ r| ≤ ((D ^ 12 : ℕ) : ℤ)) ∧
            1 / 100 ≤ torusNorm1 P (torusDot ξ (x (y, j) + u - xstar))).card : ℝ) ≤
      ((Q_m : ℝ) ^ m) * (Real.exp (-((D : ℝ) ^ (64 * d))) * (Fintype.card Ω : ℝ)) := by
    have h1 : (((Finset.univ : Finset Ω).filter fun x =>
          ∃ xstar : Fin D → ZMod P, ∀ (j : Fin S_size) (u : Fin D → ZMod P),
            torusEuclidSq P u < ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 →
            ∃ ξ : Fin D → ℤ,
              (∃ c : Fin m → ℚ, ∀ r, (ξ r : ℚ) = ∑ i : Fin m, c i * (v i r : ℚ)) ∧
              (∀ r, |ξ r| ≤ ((D ^ 12 : ℕ) : ℤ)) ∧
              1 / 100 ≤ torusNorm1 P (torusDot ξ (x (y, j) + u - xstar))).card : ℝ) ≤
        ∑ q : Fin m → Fin Q_m,
        (((Finset.univ : Finset Ω).filter fun x =>
          ∀ (j : Fin S_size) (a : Fin m → Fin A_m), φ (x (y, j) + uMap a) ∉ boxM q).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover_bad).trans Finset.card_biUnion_le
    have h2 := h1.trans (Finset.sum_le_sum fun q _ => hmiss_q q)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul] at h2
    exact h2.trans_eq (by rw [Nat.cast_pow])
  exact hcard_all.trans (by
    have hQ1 : (Q_m : ℝ) ≤ 2 * (D : ℝ) ^ (28 * d) + 1 := by exact_mod_cast hQm_le
    have hQpow : (Q_m : ℝ) ^ m ≤ (2 * (D : ℝ) ^ (28 * d) + 1) ^ d := by
      calc (Q_m : ℝ) ^ m ≤ (2 * (D : ℝ) ^ (28 * d) + 1) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ1 m
        _ ≤ (2 * (D : ℝ) ^ (28 * d) + 1) ^ d := pow_le_pow_right₀ (by
            have : (1 : ℝ) ≤ (D : ℝ) ^ (28 * d) := one_le_pow₀ (by exact_mod_cast hD_pos)
            linarith) hmd
    have := mul_le_mul_of_nonneg_right hQpow (by positivity : 0 ≤ Real.exp (-((D : ℝ) ^ (64 * d))) * (Fintype.card Ω : ℝ))
    linarith)

/-- **Proposition 2.1 (`exists_well_distributed_centers`, Hunter `arXiv:2111.01099`)** on `(ZMod P)^D`!
For `s ≥ 200`, `d = s^2`, `D = 100 * d`, `Y = D^{4 d}`, `S_size = D^{100 d}`, `M = S_size * Y = D^{104 d}`,
and any prime `P` sufficiently large (`P > d! * (D^16)^d` and `P > 4 * D^{28 d}`):
there exist centers `x : Fin Y → Fin S_size → Fin D → ZMod P` (representing `M = Y * S_size` centers
partitioned into `Y` disjoint blocks of size `S_size`) such that:
1. For any triple `(p₁, p₂, p₃) : (Fin Y × Fin S_size)^3` not all equal,
   `10 / D^4 < torusInfNorm P (x p₁.1 p₁.2 - 2 • x p₂.1 p₂.2 + x p₃.1 p₃.2)`.
2. For every `m ≤ d`, every `ℚ`-linearly independent `v : Fin m → Fin D → ℤ` with `|v_i| ≤ D^12`,
   every `x* : Fin D → ZMod P`, and every block `y : Fin Y`, there exist `j : Fin S_size` and
   `u : Fin D → ZMod P` with `torusEuclidSq P u < (1 / (10 * D^4))^2` such that for ALL
   `ξ ∈ (span_ℚ v) ∩ ℤ^D` with `|ξ| ≤ D^12`,
   `torusNorm1 P (torusDot ξ (x y j + u - x*)) < 1 / 100`. -/
private lemma exists_well_distributed_centers {s P : ℕ} [Fact (Nat.Prime P)]
    (hs : 200 ≤ s)
    (hP_fib : (s ^ 2).factorial * ((100 * s ^ 2) ^ 16) ^ (s ^ 2) < P)
    (hP_step : 4 * (100 * s ^ 2) ^ (28 * s ^ 2) < P) :
    let d : ℕ := s ^ 2
    let D : ℕ := 100 * d
    let Y : ℕ := D ^ (4 * d)
    let S_size : ℕ := D ^ (100 * d)
    ∃ x : Fin Y → Fin S_size → Fin D → ZMod P,
      (∀ p₁ p₂ p₃ : Fin Y × Fin S_size, ¬ (p₁ = p₂ ∧ p₂ = p₃) →
        (10 : ℝ) / ((D ^ 4 : ℕ) : ℝ) <
          torusInfNorm P (x p₁.1 p₁.2 - (2 : ZMod P) • x p₂.1 p₂.2 + x p₃.1 p₃.2)) ∧
      (∀ (m : ℕ), m ≤ d →
        ∀ (v : Fin m → Fin D → ℤ),
          LinearIndependent ℚ (fun i : Fin m => fun r : Fin D => (v i r : ℚ)) →
          (∀ i r, |v i r| ≤ ((D ^ 12 : ℕ) : ℤ)) →
          ∀ (xstar : Fin D → ZMod P) (y : Fin Y),
            ∃ (j : Fin S_size) (u : Fin D → ZMod P),
              torusEuclidSq P u < ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 ∧
              ∀ (ξ : Fin D → ℤ),
                (∃ c : Fin m → ℚ, ∀ r, (ξ r : ℚ) = ∑ i : Fin m, c i * (v i r : ℚ)) →
                (∀ r, |ξ r| ≤ ((D ^ 12 : ℕ) : ℤ)) →
                torusNorm1 P (torusDot ξ (x y j + u - xstar)) < 1 / 100) := by
  intro d D Y S_size
  classical
  have hd_ge : 40000 ≤ d := by dsimp [d]; nlinarith
  have hD_ge : 4000000 ≤ D := by dsimp [D]; omega
  have hD_pos : 0 < D := by omega
  let Ω := (Fin Y × Fin S_size) → (Fin D → ZMod P)
  let M : ℕ := Y * S_size
  have hΩ_card : (Fintype.card Ω : ℝ) = ((P : ℝ) ^ D) ^ M := by
    dsimp [Ω, M]
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, ZMod.card]
    push_cast; rfl
  let Bad1 : Finset Ω := (Finset.univ : Finset Ω).filter fun x =>
    ∃ p₁ p₂ p₃ : Fin Y × Fin S_size, ¬ (p₁ = p₂ ∧ p₂ = p₃) ∧
      torusInfNorm P (x p₁ - (2 : ZMod P) • x p₂ + x p₃) ≤ (10 : ℝ) / ((D ^ 4 : ℕ) : ℝ)
  have hBad1_le : (Bad1.card : ℝ) < (1 / 4 : ℝ) * (Fintype.card Ω : ℝ) :=
    prop21_bad1_lt hs hP_step
  have hBad2_single : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmd : m ≤ d)
      (v : Fin m → Fin D → ℤ)
      (hli : LinearIndependent ℚ (fun i : Fin m => fun r : Fin D => (v i r : ℚ)))
      (hv : ∀ i r, |v i r| ≤ ((D ^ 12 : ℕ) : ℤ))
      (y : Fin Y),
      (((Finset.univ : Finset Ω).filter fun x =>
          ∃ xstar : Fin D → ZMod P, ∀ (j : Fin S_size) (u : Fin D → ZMod P),
            torusEuclidSq P u < ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 →
            ∃ ξ : Fin D → ℤ,
              (∃ c : Fin m → ℚ, ∀ r, (ξ r : ℚ) = ∑ i : Fin m, c i * (v i r : ℚ)) ∧
              (∀ r, |ξ r| ≤ ((D ^ 12 : ℕ) : ℤ)) ∧
              1 / 100 ≤ torusNorm1 P (torusDot ξ (x (y, j) + u - xstar))).card : ℝ) ≤
        (2 * (D : ℝ) ^ (28 * d) + 1) ^ d * Real.exp (-((D : ℝ) ^ (64 * d))) * (Fintype.card Ω : ℝ) :=
    fun m hm1 hmd v hli hv y => prop21_bad2_single hs hP_fib hP_step m hm1 hmd v hli hv y
  -- Union bound over all `y : Fin Y`, `1 ≤ m ≤ d`, and `v : Fin m → Fin D → [-D^12, D^12]`!
  -- (Note: for `m = 0`, `span_ℚ v = {0}`, so `ξ = 0`, `torusNorm1 P 0 = 0 < 1/100` ALWAYS holds for `j = 0, u = 0`!)
  let Bad2 : Finset Ω := (Finset.univ : Finset Ω).filter fun x =>
    ∃ (m : Fin (d + 1)), 1 ≤ m.val ∧
      ∃ (v : Fin m.val → Fin D → ℤ),
        LinearIndependent ℚ (fun i : Fin m.val => fun r : Fin D => (v i r : ℚ)) ∧
        (∀ i r, |v i r| ≤ ((D ^ 12 : ℕ) : ℤ)) ∧
        ∃ (xstar : Fin D → ZMod P) (y : Fin Y),
          ∀ (j : Fin S_size) (u : Fin D → ZMod P),
            torusEuclidSq P u < ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 →
            ∃ ξ : Fin D → ℤ,
              (∃ c : Fin m.val → ℚ, ∀ r, (ξ r : ℚ) = ∑ i : Fin m.val, c i * (v i r : ℚ)) ∧
              (∀ r, |ξ r| ≤ ((D ^ 12 : ℕ) : ℤ)) ∧
              1 / 100 ≤ torusNorm1 P (torusDot ξ (x (y, j) + u - xstar))
  have hBad2_le : (Bad2.card : ℝ) < (1 / 4 : ℝ) * (Fintype.card Ω : ℝ) := by
    let BoxV (m : ℕ) : Finset (Fin m → Fin D → ℤ) :=
      Fintype.piFinset (fun _ : Fin m => Fintype.piFinset (fun _ : Fin D =>
        Finset.Icc (-((D ^ 12 : ℕ) : ℤ)) ((D ^ 12 : ℕ) : ℤ)))
    have hBad2_sub : Bad2 ⊆ (Finset.univ : Finset (Fin (d + 1))).biUnion (fun m =>
        if hm1 : 1 ≤ m.val then
          ((BoxV m.val).filter (fun v => LinearIndependent ℚ (fun i : Fin m.val => fun r : Fin D => (v i r : ℚ)))).biUnion
            (fun v => (Finset.univ : Finset (Fin Y)).biUnion (fun y =>
              (Finset.univ : Finset Ω).filter fun x =>
                ∃ xstar : Fin D → ZMod P, ∀ (j : Fin S_size) (u : Fin D → ZMod P),
                  torusEuclidSq P u < ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 →
                  ∃ ξ : Fin D → ℤ,
                    (∃ c : Fin m.val → ℚ, ∀ r, (ξ r : ℚ) = ∑ i : Fin m.val, c i * (v i r : ℚ)) ∧
                    (∀ r, |ξ r| ≤ ((D ^ 12 : ℕ) : ℤ)) ∧
                    1 / 100 ≤ torusNorm1 P (torusDot ξ (x (y, j) + u - xstar))))
        else ∅) := by
      intro x hx
      obtain ⟨m, hm1, v, hli, hv, xstar, y, hfail⟩ := (Finset.mem_filter.mp hx).2
      refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, ?_⟩
      simp only [hm1, ↓reduceDIte]
      refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨?_, hli⟩,
        Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y, Finset.mem_filter.mpr ⟨Finset.mem_univ x, xstar, hfail⟩⟩⟩
      rw [Fintype.mem_piFinset]; intro i; rw [Fintype.mem_piFinset]; intro r
      exact Finset.mem_Icc.mpr (abs_le.mp (hv i r))
    have hBoxV_card : ∀ m : ℕ, m ≤ d → ((BoxV m).card : ℝ) ≤ (D : ℝ) ^ (1300 * d ^ 2) := by
      intro m hmd
      have hcard : (BoxV m).card = (2 * D ^ 12 + 1) ^ (D * m) := by
        dsimp [BoxV]
        rw [Fintype.card_piFinset_const, Fintype.card_piFinset_const, Int.card_Icc]
        have heq : ((D : ℤ) ^ 12 + 1 - -((D : ℤ) ^ 12)).toNat = 2 * D ^ 12 + 1 := by
          have : (D : ℤ) ^ 12 + 1 - -((D : ℤ) ^ 12) = ((2 * D ^ 12 + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.toNat_natCast]
        rw [heq, ← pow_mul]
      rw [hcard, Nat.cast_pow]
      have hbase : ((2 * D ^ 12 + 1 : ℕ) : ℝ) ≤ (D : ℝ) ^ 13 := by
        have h1 : 2 * D ^ 12 + 1 ≤ D * D ^ 12 := by
          have : 3 ≤ D := by omega
          have : 1 ≤ D ^ 12 := pow_pos hD_pos 12
          nlinarith
        have h2 : D * D ^ 12 = D ^ 13 := by ring
        exact_mod_cast (h2 ▸ h1)
      calc ((2 * D ^ 12 + 1 : ℕ) : ℝ) ^ (D * m)
          ≤ ((D : ℝ) ^ 13) ^ (D * m) := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
        _ = (D : ℝ) ^ (13 * (D * m)) := by rw [← pow_mul]
        _ ≤ (D : ℝ) ^ (1300 * d ^ 2) := by
            refine pow_le_pow_right₀ (by exact_mod_cast hD_pos) ?_
            have : 13 * (D * m) ≤ 13 * (100 * d * d) := Nat.mul_le_mul_left 13 (Nat.mul_le_mul_left D hmd)
            linarith
    have hterm_m : ∀ m : Fin (d + 1),
        ((if hm1 : 1 ≤ m.val then
          ((BoxV m.val).filter (fun v => LinearIndependent ℚ (fun i : Fin m.val => fun r : Fin D => (v i r : ℚ)))).biUnion
            (fun v => (Finset.univ : Finset (Fin Y)).biUnion (fun y =>
              (Finset.univ : Finset Ω).filter fun x =>
                ∃ xstar : Fin D → ZMod P, ∀ (j : Fin S_size) (u : Fin D → ZMod P),
                  torusEuclidSq P u < ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 →
                  ∃ ξ : Fin D → ℤ,
                    (∃ c : Fin m.val → ℚ, ∀ r, (ξ r : ℚ) = ∑ i : Fin m.val, c i * (v i r : ℚ)) ∧
                    (∀ r, |ξ r| ≤ ((D ^ 12 : ℕ) : ℤ)) ∧
                    1 / 100 ≤ torusNorm1 P (torusDot ξ (x (y, j) + u - xstar))))
        else ∅).card : ℝ) ≤
        (D : ℝ) ^ (1300 * d ^ 2) * (Y : ℝ) *
          ((2 * (D : ℝ) ^ (28 * d) + 1) ^ d * Real.exp (-((D : ℝ) ^ (64 * d))) * (Fintype.card Ω : ℝ)) := by
      intro m
      split_ifs with hm1
      · have hmd : m.val ≤ d := by omega
        let Vset := (BoxV m.val).filter (fun v => LinearIndependent ℚ (fun i : Fin m.val => fun r : Fin D => (v i r : ℚ)))
        let BadVY (v : Fin m.val → Fin D → ℤ) (y : Fin Y) : Finset Ω :=
          (Finset.univ : Finset Ω).filter fun x =>
            ∃ xstar : Fin D → ZMod P, ∀ (j : Fin S_size) (u : Fin D → ZMod P),
              torusEuclidSq P u < ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 →
              ∃ ξ : Fin D → ℤ,
                (∃ c : Fin m.val → ℚ, ∀ r, (ξ r : ℚ) = ∑ i : Fin m.val, c i * (v i r : ℚ)) ∧
                (∀ r, |ξ r| ≤ ((D ^ 12 : ℕ) : ℤ)) ∧
                1 / 100 ≤ torusNorm1 P (torusDot ξ (x (y, j) + u - xstar))
        have h1 : ((Vset.biUnion (fun v => (Finset.univ : Finset (Fin Y)).biUnion (fun y => BadVY v y))).card : ℝ) ≤
            ∑ v ∈ Vset, ∑ y : Fin Y, ((BadVY v y).card : ℝ) := by
          have ha := Finset.card_biUnion_le (s := Vset) (t := fun v => (Finset.univ : Finset (Fin Y)).biUnion (fun y => BadVY v y))
          have hb : ∑ v ∈ Vset, ((Finset.univ : Finset (Fin Y)).biUnion (fun y => BadVY v y)).card ≤
              ∑ v ∈ Vset, ∑ y : Fin Y, (BadVY v y).card :=
            Finset.sum_le_sum fun v _ => Finset.card_biUnion_le
          exact_mod_cast ha.trans hb
        have h2 : ∑ v ∈ Vset, ∑ y : Fin Y, ((BadVY v y).card : ℝ) ≤
            (Vset.card : ℝ) * ((Y : ℝ) * ((2 * (D : ℝ) ^ (28 * d) + 1) ^ d * Real.exp (-((D : ℝ) ^ (64 * d))) * (Fintype.card Ω : ℝ))) := by
          calc ∑ v ∈ Vset, ∑ y : Fin Y, ((BadVY v y).card : ℝ)
              ≤ ∑ _v ∈ Vset, ((Y : ℝ) * ((2 * (D : ℝ) ^ (28 * d) + 1) ^ d * Real.exp (-((D : ℝ) ^ (64 * d))) * (Fintype.card Ω : ℝ))) := by
                refine Finset.sum_le_sum fun v hv_mem => ?_
                have hli := (Finset.mem_filter.mp hv_mem).2
                have hv_bnd : ∀ i r, |v i r| ≤ ((D ^ 12 : ℕ) : ℤ) := by
                  intro i r
                  have := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv_mem).1 i) r
                  exact abs_le.mpr (Finset.mem_Icc.mp this)
                calc ∑ y : Fin Y, ((BadVY v y).card : ℝ)
                    ≤ ∑ _y : Fin Y, ((2 * (D : ℝ) ^ (28 * d) + 1) ^ d * Real.exp (-((D : ℝ) ^ (64 * d))) * (Fintype.card Ω : ℝ)) :=
                      Finset.sum_le_sum fun y _ => hBad2_single m.val hm1 hmd v hli hv_bnd y
                  _ = (Y : ℝ) * _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = (Vset.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hfilt_le : (Vset.card : ℝ) ≤ (D : ℝ) ^ (1300 * d ^ 2) :=
          (by exact_mod_cast Finset.card_filter_le _ _ : (Vset.card : ℝ) ≤ ((BoxV m.val).card : ℝ)).trans (hBoxV_card m.val hmd)
        have htot := h1.trans h2
        have hmul := mul_le_mul_of_nonneg_right hfilt_le
          (by positivity : 0 ≤ (Y : ℝ) * ((2 * (D : ℝ) ^ (28 * d) + 1) ^ d * Real.exp (-((D : ℝ) ^ (64 * d))) * (Fintype.card Ω : ℝ)))
        linarith
      · simp; positivity
    have hBad2_sum : (Bad2.card : ℝ) ≤
        ((d + 1 : ℕ) : ℝ) * ((D : ℝ) ^ (1300 * d ^ 2) * (Y : ℝ) *
          ((2 * (D : ℝ) ^ (28 * d) + 1) ^ d * Real.exp (-((D : ℝ) ^ (64 * d))) * (Fintype.card Ω : ℝ))) := by
      have h1 : (Bad2.card : ℝ) ≤ ∑ m : Fin (d + 1),
          ((if hm1 : 1 ≤ m.val then
            ((BoxV m.val).filter (fun v => LinearIndependent ℚ (fun i : Fin m.val => fun r : Fin D => (v i r : ℚ)))).biUnion
              (fun v => (Finset.univ : Finset (Fin Y)).biUnion (fun y =>
                (Finset.univ : Finset Ω).filter fun x =>
                  ∃ xstar : Fin D → ZMod P, ∀ (j : Fin S_size) (u : Fin D → ZMod P),
                    torusEuclidSq P u < ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 →
                    ∃ ξ : Fin D → ℤ,
                      (∃ c : Fin m.val → ℚ, ∀ r, (ξ r : ℚ) = ∑ i : Fin m.val, c i * (v i r : ℚ)) ∧
                      (∀ r, |ξ r| ≤ ((D ^ 12 : ℕ) : ℤ)) ∧
                      1 / 100 ≤ torusNorm1 P (torusDot ξ (x (y, j) + u - xstar))))
          else ∅).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hBad2_sub).trans Finset.card_biUnion_le
      exact h1.trans ((Finset.sum_le_sum fun m _ => hterm_m m).trans (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    have hpref_lt : ((d + 1 : ℕ) : ℝ) * ((D : ℝ) ^ (1300 * d ^ 2) * (Y : ℝ) *
        ((2 * (D : ℝ) ^ (28 * d) + 1) ^ d * Real.exp (-((D : ℝ) ^ (64 * d))))) < 1 / 4 := by
      have h4_le : 4 * (((d + 1 : ℕ) : ℝ) * ((D : ℝ) ^ (1300 * d ^ 2) * (Y : ℝ) *
          (2 * (D : ℝ) ^ (28 * d) + 1) ^ d)) ≤ (D : ℝ) ^ (1400 * d ^ 2) := by
        have h4d1 : 4 * ((d + 1 : ℕ) : ℝ) ≤ (D : ℝ) := by
          have : 4 * (d + 1) ≤ D := by dsimp [D]; omega
          exact_mod_cast this
        have hY_eq : (Y : ℝ) = (D : ℝ) ^ (4 * d) := by dsimp [Y]; push_cast; rfl
        have hbox_le : (2 * (D : ℝ) ^ (28 * d) + 1) ^ d ≤ (D : ℝ) ^ (29 * d ^ 2) := by
          have h1 : 2 * (D : ℝ) ^ (28 * d) + 1 ≤ (D : ℝ) ^ (29 * d) := by
            have : 2 * D ^ (28 * d) + 1 ≤ D ^ (29 * d) := by
              have hle : 3 * D ^ (28 * d) ≤ D ^ (29 * d) := by
                calc 3 * D ^ (28 * d) ≤ D ^ d * D ^ (28 * d) :=
                      Nat.mul_le_mul_right _ (le_trans (by omega : 3 ≤ D) (Nat.le_self_pow (by omega) D))
                  _ = D ^ (29 * d) := by rw [← pow_add]; congr 1; ring
              have : 1 ≤ D ^ (28 * d) := pow_pos hD_pos _
              omega
            exact_mod_cast this
          calc (2 * (D : ℝ) ^ (28 * d) + 1) ^ d ≤ ((D : ℝ) ^ (29 * d)) ^ d := pow_le_pow_left₀ (by positivity) h1 d
            _ = (D : ℝ) ^ (29 * d ^ 2) := by rw [← pow_mul]; congr 1; ring
        have hprod : (D : ℝ) * ((D : ℝ) ^ (1300 * d ^ 2) * (D : ℝ) ^ (4 * d) * (D : ℝ) ^ (29 * d ^ 2)) ≤
            (D : ℝ) ^ (1400 * d ^ 2) := by
          have heq : (D : ℝ) * ((D : ℝ) ^ (1300 * d ^ 2) * (D : ℝ) ^ (4 * d) * (D : ℝ) ^ (29 * d ^ 2)) =
              (D : ℝ) ^ (1 + 1300 * d ^ 2 + 4 * d + 29 * d ^ 2) := by
            rw [pow_add, pow_add, pow_add, pow_one]; ring
          rw [heq]
          refine pow_le_pow_right₀ (by exact_mod_cast hD_pos) ?_
          nlinarith
        have hmul1 : 4 * (((d + 1 : ℕ) : ℝ) * ((D : ℝ) ^ (1300 * d ^ 2) * (Y : ℝ) * (2 * (D : ℝ) ^ (28 * d) + 1) ^ d)) =
            (4 * ((d + 1 : ℕ) : ℝ)) * ((D : ℝ) ^ (1300 * d ^ 2) * (D : ℝ) ^ (4 * d) * (2 * (D : ℝ) ^ (28 * d) + 1) ^ d) := by
          rw [hY_eq]; ring
        rw [hmul1]
        exact (mul_le_mul h4d1 (mul_le_mul_of_nonneg_left hbox_le (by positivity))
          (by positivity) (by positivity)).trans hprod
      have hexp_gt : (D : ℝ) ^ (1400 * d ^ 2) < Real.exp ((D : ℝ) ^ (64 * d)) := by
        refine D_pow_lt_exp (by omega) ?_
        have h1 : (1400 * d ^ 2) * (20 * s) < D ^ 3 := by
          have h5 : 28000 * s ^ 5 < 1000000 * s ^ 6 := by nlinarith [pow_pos (by omega : 0 < s) 5]
          have hlhs : (1400 * d ^ 2) * (20 * s) = 28000 * s ^ 5 := by dsimp [d]; ring
          have hrhs : D ^ 3 = 1000000 * s ^ 6 := by dsimp [D, d]; ring
          omega
        have h2 : D ^ 3 ≤ D ^ (64 * d) := Nat.pow_le_pow_right hD_pos (by omega)
        have h3 : (1400 * d ^ 2) * (20 * s) < D ^ (64 * d) := lt_of_lt_of_le h1 h2
        exact_mod_cast h3
      rw [Real.exp_neg]
      have hpos_e : 0 < Real.exp ((D : ℝ) ^ (64 * d)) := Real.exp_pos _
      rw [show ((d + 1 : ℕ) : ℝ) * ((D : ℝ) ^ (1300 * d ^ 2) * (Y : ℝ) *
            ((2 * (D : ℝ) ^ (28 * d) + 1) ^ d * (Real.exp ((D : ℝ) ^ (64 * d)))⁻¹)) =
          (((d + 1 : ℕ) : ℝ) * ((D : ℝ) ^ (1300 * d ^ 2) * (Y : ℝ) * (2 * (D : ℝ) ^ (28 * d) + 1) ^ d)) /
            Real.exp ((D : ℝ) ^ (64 * d)) by ring]
      rw [div_lt_div_iff₀ hpos_e (by norm_num)]
      linarith
    have hP_posR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime P).pos
    have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by rw [hΩ_card]; positivity
    calc (Bad2.card : ℝ)
        ≤ (((d + 1 : ℕ) : ℝ) * ((D : ℝ) ^ (1300 * d ^ 2) * (Y : ℝ) *
            ((2 * (D : ℝ) ^ (28 * d) + 1) ^ d * Real.exp (-((D : ℝ) ^ (64 * d)))))) * (Fintype.card Ω : ℝ) := by linarith
      _ < (1 / 4 : ℝ) * (Fintype.card Ω : ℝ) := mul_lt_mul_of_pos_right hpref_lt hΩ_pos
  -- Since `|Bad1 ∪ Bad2| < (1/2) * |Ω| < |Ω|`, there exists `x ∈ Ω \ (Bad1 ∪ Bad2)`!
  have hex : ∃ x : Ω, x ∉ Bad1 ∧ x ∉ Bad2 := by
    have hcard_lt : (Bad1 ∪ Bad2).card < (Finset.univ : Finset Ω).card := by
      have hR : ((Bad1 ∪ Bad2).card : ℝ) < (Fintype.card Ω : ℝ) := by
        have hu : ((Bad1 ∪ Bad2).card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
          exact_mod_cast Finset.card_union_le Bad1 Bad2
        have hP_posR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime P).pos
        have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by rw [hΩ_card]; positivity
        linarith
      rw [Finset.card_univ]; exact_mod_cast hR
    obtain ⟨x, _, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    exact ⟨x, fun h => hx_not (Finset.mem_union_left _ h), fun h => hx_not (Finset.mem_union_right _ h)⟩
  obtain ⟨x, hx1, hx2⟩ := hex
  refine ⟨fun y j => x (y, j), ?_, ?_⟩
  · intro p₁ p₂ p₃ hne
    by_contra hle; push Not at hle
    exact hx1 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, p₁, p₂, p₃, hne, hle⟩)
  · intro m hmd v hli hv xstar y
    by_cases hm0 : m = 0
    · -- `m = 0`: `ξ = 0`, pick `j = 0`, `u = 0`!
      refine ⟨⟨0, pow_pos hD_pos _⟩, 0, ?_, ?_⟩
      · dsimp [torusEuclidSq]; simp [torusNorm1_zero]; positivity
      · intro ξ ⟨c, hc⟩ _
        have hξ0 : ξ = 0 := by
          ext r; have hr := hc r; subst hm0; simp at hr; exact_mod_cast hr
        rw [hξ0, torusDot_zero_left, torusNorm1_zero]; norm_num
    · by_contra hfail; push Not at hfail
      exact hx2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨m, Nat.lt_succ_of_le hmd⟩, Nat.pos_of_ne_zero hm0, v, hli, hv, xstar, y, hfail⟩)

/-- **Section 3 (`blue_no_3AP`, Hunter `arXiv:2111.01099`)**:
If the centers `x` satisfy Proposition 2.1 Condition 1 (`10 / D^4 < ‖x_{p₁} - 2 x_{p₂} + x_{p₃}‖_∞`)
and `θ` avoids the small box (`1 / D^{d+2} ≤ ‖diff • θ‖_∞` for all `1 ≤ diff < N`), then the
thin-shell coloring around `x` with shell width `δ_A = 1 / (2 D^{2 d})` and outer radii in `[ρ/2, ρ]`
contains NO blue `3`-term arithmetic progression `{a, a + diff, a + 2 diff}` inside `[0, N)`. -/
private lemma blue_no_3AP {s P : ℕ} [Fact (Nat.Prime P)] (hs : 200 ≤ s) (_hodd : P % 2 = 1)
    (x : Fin ((100 * s ^ 2) ^ (4 * s ^ 2)) → Fin ((100 * s ^ 2) ^ (100 * s ^ 2)) → Fin (100 * s ^ 2) → ZMod P)
    (e : Fin ((100 * s ^ 2) ^ (4 * s ^ 2)) → Fin ((100 * s ^ 2) ^ (100 * s ^ 2)) → Fin ((100 * s ^ 2) ^ (2 * s ^ 2 - 4)))
    (θ : Fin (100 * s ^ 2) → ZMod P)
    (hx1 : ∀ p₁ p₂ p₃ : Fin ((100 * s ^ 2) ^ (4 * s ^ 2)) × Fin ((100 * s ^ 2) ^ (100 * s ^ 2)),
      ¬ (p₁ = p₂ ∧ p₂ = p₃) →
      (10 : ℝ) / (((100 * s ^ 2) ^ 4 : ℕ) : ℝ) <
        torusInfNorm P (x p₁.1 p₁.2 - (2 : ZMod P) • x p₂.1 p₂.2 + x p₃.1 p₃.2))
    (hθ_A : ∀ diff : ℕ, 1 ≤ diff → diff < (100 * s ^ 2) ^ (50 * (s ^ 2) ^ 2) →
      (1 : ℝ) / (((100 * s ^ 2) ^ (s ^ 2 + 2) : ℕ) : ℝ) ≤ torusInfNorm P ((diff : ZMod P) • θ))
    {a diff : ℕ} (hdiff1 : 1 ≤ diff) (hN : a + 2 * diff < (100 * s ^ 2) ^ (50 * (s ^ 2) ^ 2)) :
    let d : ℕ := s ^ 2
    let D : ℕ := 100 * d
    let ρ : ℝ := 1 / ((D ^ 4 : ℕ) : ℝ)
    let δ_A : ℝ := 1 / (2 * ((D ^ (2 * d) : ℕ) : ℝ))
    let rad (y : Fin (D ^ (4 * d))) (j : Fin (D ^ (100 * d))) : ℝ :=
      ρ / 2 + (((e y j).val + 1 : ℕ) : ℝ) * δ_A
    let IsBlue (n : ℕ) : Prop :=
      ∃ (y : Fin (D ^ (4 * d))) (j : Fin (D ^ (100 * d))),
        (rad y j - δ_A) ^ 2 ≤ torusEuclidSq P ((n : ZMod P) • θ - x y j) ∧
        torusEuclidSq P ((n : ZMod P) • θ - x y j) < (rad y j) ^ 2
    ¬ (IsBlue a ∧ IsBlue (a + diff) ∧ IsBlue (a + 2 * diff)) := by
  intro d D ρ δ_A rad IsBlue ⟨⟨y₁, j₁, h1_lo, h1_hi⟩, ⟨y₂, j₂, h2_lo, h2_hi⟩, ⟨y₃, j₃, h3_lo, h3_hi⟩⟩
  have hd_ge : 40000 ≤ d := by dsimp [d]; nlinarith
  have hD_ge : 4000000 ≤ D := by dsimp [D]; omega
  have hD_pos : 0 < D := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime P).pos
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt : ρ < 1 / 10 := by
    dsimp [ρ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : 10 < D ^ 4 := lt_of_lt_of_le (by omega : 10 < D) (Nat.le_self_pow (by omega) D)
    exact_mod_cast (by omega : 1 * 10 < 1 * D ^ 4)
  have hrad_le : ∀ y j, rad y j ≤ ρ := by
    intro y j; dsimp [rad]
    have he_le : ((e y j).val + 1 : ℕ) ≤ D ^ (2 * d - 4) := (e y j).isLt
    have he_R : (((e y j).val + 1 : ℕ) : ℝ) ≤ ((D ^ (2 * d - 4) : ℕ) : ℝ) := by exact_mod_cast he_le
    have hprod : ((D ^ (2 * d - 4) : ℕ) : ℝ) * δ_A = ρ / 2 := by
      dsimp [δ_A, ρ]
      have hpow : D ^ (2 * d) = D ^ (2 * d - 4) * D ^ 4 := by rw [← pow_add]; congr 1; omega
      have hpowR : ((D ^ (2 * d) : ℕ) : ℝ) = ((D ^ (2 * d - 4) : ℕ) : ℝ) * ((D ^ 4 : ℕ) : ℝ) := by
        exact_mod_cast hpow
      rw [hpowR]; field_simp
    have hδ_nn : 0 ≤ δ_A := by dsimp [δ_A]; positivity
    have h1 := mul_le_mul_of_nonneg_right he_R hδ_nn
    linarith
  -- Every coordinate of `u_t = n_t • θ - x p_t` has `torusNorm1 < ρ`!
  have hcoord_lt : ∀ (z : Fin D → ZMod P) (r : ℝ), 0 ≤ r → r ≤ ρ → torusEuclidSq P z < r ^ 2 →
      ∀ i : Fin D, torusNorm1 P (z i) < ρ := by
    intro z r hr0 hrρ hsq i
    have h1 : (torusNorm1 P (z i)) ^ 2 ≤ torusEuclidSq P z :=
      Finset.single_le_sum (fun j _ => sq_nonneg (torusNorm1 P (z j))) (Finset.mem_univ i)
    have h2 : (torusNorm1 P (z i)) ^ 2 < ρ ^ 2 :=
      lt_of_le_of_lt h1 (lt_of_lt_of_le hsq (pow_le_pow_left₀ hr0 hrρ 2))
    nlinarith [torusNorm1_nonneg P (z i)]
  have hrad_nn : ∀ y j, 0 ≤ rad y j := fun y j => by dsimp [rad, ρ, δ_A]; positivity
  let u₁ : Fin D → ZMod P := (a : ZMod P) • θ - x y₁ j₁
  let u₂ : Fin D → ZMod P := ((a + diff : ℕ) : ZMod P) • θ - x y₂ j₂
  let u₃ : Fin D → ZMod P := ((a + 2 * diff : ℕ) : ZMod P) • θ - x y₃ j₃
  have hu₁ : ∀ i, torusNorm1 P (u₁ i) < ρ := hcoord_lt u₁ (rad y₁ j₁) (hrad_nn y₁ j₁) (hrad_le y₁ j₁) h1_hi
  have hu₂ : ∀ i, torusNorm1 P (u₂ i) < ρ := hcoord_lt u₂ (rad y₂ j₂) (hrad_nn y₂ j₂) (hrad_le y₂ j₂) h2_hi
  have hu₃ : ∀ i, torusNorm1 P (u₃ i) < ρ := hcoord_lt u₃ (rad y₃ j₃) (hrad_nn y₃ j₃) (hrad_le y₃ j₃) h3_hi
  -- Step 1: By Condition 1 of Prop 2.1, `(y₁, j₁) = (y₂, j₂) = (y₃, j₃)`!
  have hsame : (y₁, j₁) = (y₂, j₂) ∧ (y₂, j₂) = (y₃, j₃) := by
    by_contra hne
    have hgt := hx1 (y₁, j₁) (y₂, j₂) (y₃, j₃) hne
    have hle : torusInfNorm P (x y₁ j₁ - (2 : ZMod P) • x y₂ j₂ + x y₃ j₃) ≤ 4 * ρ := by
      have hcoord : ∀ i : Fin D,
          torusNorm1 P ((x y₁ j₁ - (2 : ZMod P) • x y₂ j₂ + x y₃ j₃) i) ≤ 4 * ρ := by
        intro i
        have hid : (x y₁ j₁ - (2 : ZMod P) • x y₂ j₂ + x y₃ j₃) i =
            ((-1 : ℤ) : ZMod P) * u₁ i + ((2 : ℤ) : ZMod P) * u₂ i + ((-1 : ℤ) : ZMod P) * u₃ i := by
          simp only [u₁, u₂, u₃, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
          ring
        rw [hid]
        calc torusNorm1 P (((-1 : ℤ) : ZMod P) * u₁ i + ((2 : ℤ) : ZMod P) * u₂ i + ((-1 : ℤ) : ZMod P) * u₃ i)
            ≤ torusNorm1 P (((-1 : ℤ) : ZMod P) * u₁ i + ((2 : ℤ) : ZMod P) * u₂ i) +
                torusNorm1 P (((-1 : ℤ) : ZMod P) * u₃ i) := torusNorm1_add_le _ _
          _ ≤ (torusNorm1 P (((-1 : ℤ) : ZMod P) * u₁ i) + torusNorm1 P (((2 : ℤ) : ZMod P) * u₂ i)) +
                torusNorm1 P (((-1 : ℤ) : ZMod P) * u₃ i) :=
              add_le_add (torusNorm1_add_le _ _) le_rfl
          _ ≤ (torusNorm1 P (u₁ i) + |(2 : ℝ)| * torusNorm1 P (u₂ i)) + torusNorm1 P (u₃ i) := by
              have h1 := torusNorm1_int_mul_le (P := P) (-1) (u₁ i)
              have h3 := torusNorm1_int_mul_le (P := P) (-1) (u₃ i)
              have hmul := torusNorm1_int_mul_le (P := P) 2 (u₂ i)
              have h1eq : (|(-1 : ℤ)| : ℝ) = 1 := by norm_num
              have h2eq : (|(2 : ℤ)| : ℝ) = |(2 : ℝ)| := by norm_num
              rw [h1eq, one_mul] at h1 h3
              rw [h2eq] at hmul
              linarith
          _ ≤ 4 * ρ := by norm_num; linarith [hu₁ i, hu₂ i, hu₃ i]
      dsimp [torusInfNorm]
      have hD_pos' : 0 < 100 * s ^ 2 := hD_pos
      simp only [hD_pos', ↓reduceDIte, Finset.sup'_le_iff]
      intro i _; exact hcoord i
    have h10 : (10 : ℝ) / ((D ^ 4 : ℕ) : ℝ) = 10 * ρ := by dsimp [ρ]; ring
    linarith
  obtain ⟨h12, h23⟩ := hsame
  have hy12 : y₁ = y₂ := congrArg Prod.fst h12
  have hj12 : j₁ = j₂ := congrArg Prod.snd h12
  have hy23 : y₂ = y₃ := congrArg Prod.fst h23
  have hj23 : j₂ = j₃ := congrArg Prod.snd h23
  subst hy12 hj12 hy23 hj23
  -- Step 2: Parallelogram law on the balanced representatives `b_t i = balRep(u_t i) / P`!
  have hpara_coord : ∀ i : Fin D,
      (torusNorm1 P ((diff : ZMod P) * θ i)) ^ 2 =
        ((torusNorm1 P (u₁ i)) ^ 2 + (torusNorm1 P (u₃ i)) ^ 2) / 2 - (torusNorm1 P (u₂ i)) ^ 2 := by
    intro i
    let z₁ : ℤ := balRep P (u₁ i)
    let z₂ : ℤ := balRep P (u₂ i)
    let z₃ : ℤ := balRep P (u₃ i)
    have hz1_lt : |(z₁ : ℝ)| < ρ * (P : ℝ) := by
      have := hu₁ i; dsimp [torusNorm1] at this; rwa [div_lt_iff₀ hP_pos] at this
    have hz2_lt : |(z₂ : ℝ)| < ρ * (P : ℝ) := by
      have := hu₂ i; dsimp [torusNorm1] at this; rwa [div_lt_iff₀ hP_pos] at this
    have hz3_lt : |(z₃ : ℝ)| < ρ * (P : ℝ) := by
      have := hu₃ i; dsimp [torusNorm1] at this; rwa [div_lt_iff₀ hP_pos] at this
    have hz_ap : z₁ + z₃ = 2 * z₂ := by
      have hmod : ((z₁ + z₃ - 2 * z₂ : ℤ) : ZMod P) = 0 := by
        push_cast; rw [balRep_coe_eq, balRep_coe_eq, balRep_coe_eq]
        dsimp [u₁, u₂, u₃]; push_cast; ring
      obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp hmod
      have hltP : |(z₁ + z₃ - 2 * z₂ : ℝ)| < (P : ℝ) := by
        calc |(z₁ : ℝ) + (z₃ : ℝ) - 2 * (z₂ : ℝ)|
            ≤ |(z₁ : ℝ)| + |(z₃ : ℝ)| + 2 * |(z₂ : ℝ)| := by
              rw [sub_eq_add_neg]
              have h1 := abs_add_le ((z₁ : ℝ) + (z₃ : ℝ)) (-(2 * (z₂ : ℝ)))
              have h2 := abs_add_le (z₁ : ℝ) (z₃ : ℝ)
              rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
              linarith
          _ < 4 * ρ * (P : ℝ) := by linarith
          _ < (P : ℝ) := by nlinarith
      have hq0 : q = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have hqR : (z₁ : ℝ) + (z₃ : ℝ) - 2 * (z₂ : ℝ) = (P : ℝ) * (q : ℝ) := by exact_mod_cast hq
        rw [hqR, abs_mul, abs_of_pos hP_pos] at hltP; nlinarith
      rw [hq0, mul_zero] at hq; omega
    have hdiff_bal : balRep P ((diff : ZMod P) * θ i) = z₂ - z₁ := by
      have hmod : (diff : ZMod P) * θ i = ((z₂ - z₁ : ℤ) : ZMod P) := by
        push_cast; rw [balRep_coe_eq, balRep_coe_eq]
        dsimp [u₁, u₂]; push_cast; ring
      have h2ltP : 2 * |z₂ - z₁| < (P : ℤ) := by
        have hR : 2 * |(z₂ : ℝ) - (z₁ : ℝ)| < (P : ℝ) := by
          have := abs_sub (z₂ : ℝ) (z₁ : ℝ)
          nlinarith
        exact_mod_cast hR
      rw [hmod, balRep_intCast h2ltP]
    dsimp [torusNorm1]
    rw [hdiff_bal]
    have hsq_abs : ∀ t : ℤ, (|(t : ℝ)| / (P : ℝ)) ^ 2 = ((t : ℝ) / (P : ℝ)) ^ 2 := fun t => by
      rw [div_pow, sq_abs, div_pow]
    rw [hsq_abs, hsq_abs, hsq_abs, hsq_abs]
    have hz3R : (z₃ : ℝ) = 2 * (z₂ : ℝ) - (z₁ : ℝ) := by
      have : z₃ = 2 * z₂ - z₁ := by omega
      exact_mod_cast this
    push_cast; rw [hz3R]; ring
  -- Step 3: Sum over `i : Fin D` to get `torusEuclidSq P (diff • θ) < (1 / D^{d+2})^2`, contradicting `hθ_A`!
  have heuclid_lt : torusEuclidSq P ((diff : ZMod P) • θ) < ((1 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)) ^ 2 := by
    have hsum : torusEuclidSq P ((diff : ZMod P) • θ) =
        (torusEuclidSq P u₁ + torusEuclidSq P u₃) / 2 - torusEuclidSq P u₂ := by
      dsimp [torusEuclidSq]
      rw [Finset.sum_congr rfl fun i _ => hpara_coord i, Finset.sum_sub_distrib, ← Finset.sum_div,
        Finset.sum_add_distrib]
    rw [hsum]
    have hbound : (torusEuclidSq P u₁ + torusEuclidSq P u₃) / 2 - torusEuclidSq P u₂ <
        2 * ρ * δ_A := by
      have hr : rad y₁ j₁ ≤ ρ := hrad_le y₁ j₁
      have hδ : 0 < δ_A := by dsimp [δ_A]; positivity
      nlinarith
    have h2ρδ : 2 * ρ * δ_A = ((1 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)) ^ 2 := by
      dsimp [ρ, δ_A]
      have hpow : D ^ 4 * D ^ (2 * d) = (D ^ (d + 2)) ^ 2 := by
        rw [← pow_add, ← pow_mul]; congr 1; ring
      have hpowR : ((D ^ 4 : ℕ) : ℝ) * ((D ^ (2 * d) : ℕ) : ℝ) = ((D ^ (d + 2) : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast hpow
      rw [div_pow, one_pow, ← hpowR]; field_simp
    linarith
  have hinf_lt : torusInfNorm P ((diff : ZMod P) • θ) < (1 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ) := by
    refine (torusInfNorm_lt_iff hD_pos _).mpr fun i => ?_
    have h1 : (torusNorm1 P (((diff : ZMod P) • θ) i)) ^ 2 ≤ torusEuclidSq P ((diff : ZMod P) • θ) :=
      Finset.single_le_sum (fun j _ => sq_nonneg (torusNorm1 P (((diff : ZMod P) • θ) j))) (Finset.mem_univ i)
    have h2 : (torusNorm1 P (((diff : ZMod P) • θ) i)) ^ 2 < ((1 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)) ^ 2 :=
      lt_of_le_of_lt h1 heuclid_lt
    have hpos : (0 : ℝ) < (1 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ) := by positivity
    nlinarith [torusNorm1_nonneg P (((diff : ZMod P) • θ) i)]
  have hinf_ge := hθ_A diff hdiff1 (by omega)
  linarith

/-- **Section 4 (`exists_good_theta`, Hunter `arXiv:2111.01099`)**:
There exists a rotation vector `θ : Fin D → ZMod P` simultaneously satisfying:
1. (Small-step avoidance) For all `1 ≤ diff < N`, `1 / D^{d+2} ≤ torusInfNorm P (diff • θ)`.
2. (Diophantine rank bound) For all `1 ≤ diff < N`, there do NOT exist `d + 1` linearly
   independent integer vectors `ξ : Fin (d + 1) → [-k, k]^D` all satisfying
   `torusNorm1 P (diff * (ξ i · θ)) < 1 / D^{1500 d}`. -/
private lemma exists_good_theta {s P : ℕ} [Fact (Nat.Prime P)] (hs : 200 ≤ s)
    (hP_fib : (s ^ 2 + 1).factorial * ((100 * s ^ 2) ^ 12) ^ (s ^ 2 + 1) < P)
    (hP_tau : 10 * (100 * s ^ 2) ^ (1500 * s ^ 2) < P)
    (hP_N : (100 * s ^ 2) ^ (50 * (s ^ 2) ^ 2) < P) :
    let d : ℕ := s ^ 2
    let D : ℕ := 100 * d
    let k : ℕ := D ^ 12
    let N : ℕ := D ^ (50 * d ^ 2)
    ∃ θ : Fin D → ZMod P,
      (∀ diff : ℕ, 1 ≤ diff → diff < N →
        (1 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ) ≤ torusInfNorm P ((diff : ZMod P) • θ)) ∧
      (∀ diff : ℕ, 1 ≤ diff → diff < N →
        ∀ ξ : Fin (d + 1) → Fin D → ℤ,
          LinearIndependent ℚ (fun i : Fin (d + 1) => fun r : Fin D => (ξ i r : ℚ)) →
          (∀ i r, |ξ i r| ≤ (k : ℤ)) →
          ∃ i : Fin (d + 1), (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ) ≤
            torusNorm1 P ((diff : ZMod P) * torusDot (ξ i) θ)) := by
  intro d D k N
  classical
  have hd_ge : 40000 ≤ d := by dsimp [d]; nlinarith
  have hD_ge : 4000000 ≤ D := by dsimp [D]; omega
  have hD_pos : 0 < D := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime P).pos
  have hdiff_ne0 : ∀ diff : ℕ, 1 ≤ diff → diff < N → (diff : ZMod P) ≠ 0 := by
    intro diff h1 hlt h0
    have hdvd : P ∣ diff := (ZMod.natCast_eq_zero_iff diff P).mp h0
    have hle : P ≤ diff := Nat.le_of_dvd (by omega) hdvd
    have hP_N' : N < P := hP_N
    omega
  -- Part A: `#BadA < (1/4) * P^D`!
  let BadA : Finset (Fin D → ZMod P) := (Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
    ∃ diff : ℕ, 1 ≤ diff ∧ diff < N ∧ torusInfNorm P ((diff : ZMod P) • θ) < (1 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)
  have hBadA_lt : (BadA.card : ℝ) < (1 / 4 : ℝ) * (P : ℝ) ^ D := by
    have hsub : BadA ⊆ (Finset.Ico 1 N).biUnion fun diff =>
        (Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
          torusInfNorm P ((diff : ZMod P) • θ) ≤ (1 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ) := by
      intro θ hθ
      obtain ⟨diff, h1, h2, hlt⟩ := (Finset.mem_filter.mp hθ).2
      exact Finset.mem_biUnion.mpr ⟨diff, Finset.mem_Ico.mpr ⟨h1, h2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hlt⟩⟩
    have hsingle : ∀ diff ∈ Finset.Ico 1 N,
        (((Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
            torusInfNorm P ((diff : ZMod P) • θ) ≤ (1 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)).card : ℝ) ≤
          ((3 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)) ^ D * (P : ℝ) ^ D := by
      intro diff hdiff
      rw [Finset.mem_Ico] at hdiff
      have hne0 : (diff : ZMod P) ≠ 0 := hdiff_ne0 diff hdiff.1 hdiff.2
      have hbij : ((Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
            torusInfNorm P ((diff : ZMod P) • θ) ≤ (1 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)).card =
          ((Finset.univ : Finset (Fin D → ZMod P)).filter fun z =>
            torusInfNorm P z ≤ (1 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)).card := by
        refine Finset.card_bij (fun θ _ => (diff : ZMod P) • θ) ?_ ?_ ?_
        · intro θ hθ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hθ).2⟩
        · intro θ₁ _ θ₂ _ heq; ext i
          exact mul_left_cancel₀ hne0 (congrFun heq i)
        · intro z hz
          refine ⟨(diff : ZMod P)⁻¹ • z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [smul_smul, mul_inv_cancel₀ hne0, one_smul]; exact (Finset.mem_filter.mp hz).2
          · rw [smul_smul, mul_inv_cancel₀ hne0, one_smul]
      rw [hbij]
      have hball := card_small_infBall (P := P) hD_pos ((1 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)) (by positivity)
      have h1le : (1 : ℝ) ≤ (P : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ) := by
        rw [one_le_div (by positivity)]
        have h1 : D ^ (d + 2) ≤ D ^ (1500 * d) := Nat.pow_le_pow_right hD_pos (by omega)
        have hP_tau' : 10 * D ^ (1500 * d) < P := hP_tau
        exact_mod_cast (show D ^ (d + 2) ≤ P by omega)
      have hstep : 2 * ((1 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)) * (P : ℝ) + 1 ≤
          ((3 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)) * (P : ℝ) := by ring_nf at h1le ⊢; linarith
      calc _ ≤ (2 * ((1 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)) * (P : ℝ) + 1) ^ D := hball
        _ ≤ (((3 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)) * (P : ℝ)) ^ D := pow_le_pow_left₀ (by positivity) hstep D
        _ = ((3 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)) ^ D * (P : ℝ) ^ D := mul_pow _ _ D
    have hsum : (BadA.card : ℝ) ≤ (N : ℝ) * (((3 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)) ^ D * (P : ℝ) ^ D) := by
      have h1 : (BadA.card : ℝ) ≤ ∑ diff ∈ Finset.Ico 1 N,
          (((Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
            torusInfNorm P ((diff : ZMod P) • θ) ≤ (1 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 := h1.trans (Finset.sum_le_sum hsingle)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      have hIco : ((Finset.Ico 1 N).card : ℝ) ≤ (N : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le N 1
      exact h2.trans (mul_le_mul_of_nonneg_right hIco (by positivity))
    have hratio : (N : ℝ) * ((3 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)) ^ D < 1 / 4 := by
      have h3D : (3 : ℝ) ^ D ≤ (D : ℝ) ^ D := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (show 3 ≤ D by omega)) D
      have hN_eq : (N : ℝ) = (D : ℝ) ^ (50 * d ^ 2) := by dsimp [N]; push_cast; rfl
      have hden : (((D ^ (d + 2) : ℕ) : ℝ)) ^ D = (D : ℝ) ^ ((d + 2) * D) := by push_cast; rw [← pow_mul]
      rw [div_pow, hN_eq, hden, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h4 : (4 : ℝ) < (D : ℝ) := by exact_mod_cast (show 4 < D by omega)
      calc (D : ℝ) ^ (50 * d ^ 2) * (3 : ℝ) ^ D * 4
          ≤ (D : ℝ) ^ (50 * d ^ 2) * (D : ℝ) ^ D * 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3D (by positivity)) (by norm_num)
        _ < (D : ℝ) ^ (50 * d ^ 2) * (D : ℝ) ^ D * (D : ℝ) :=
            mul_lt_mul_of_pos_left h4 (by positivity)
        _ = (D : ℝ) ^ (50 * d ^ 2 + D + 1) := by rw [← pow_add, ← pow_succ]
        _ ≤ 1 * (D : ℝ) ^ ((d + 2) * D) := by
            rw [one_mul]; refine pow_le_pow_right₀ (by exact_mod_cast hD_pos) ?_
            have hDeq : D = 100 * d := rfl
            nlinarith
    have hPD_pos : (0 : ℝ) < (P : ℝ) ^ D := pow_pos hP_pos D
    calc (BadA.card : ℝ) ≤ ((N : ℝ) * ((3 : ℝ) / ((D ^ (d + 2) : ℕ) : ℝ)) ^ D) * (P : ℝ) ^ D := by linarith
      _ < (1 / 4 : ℝ) * (P : ℝ) ^ D := mul_lt_mul_of_pos_right hratio hPD_pos
  -- Part B: `#BadB < (1/4) * P^D`!
  let BoxXi : Finset (Fin (d + 1) → Fin D → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(k : ℤ)) (k : ℤ)
  let Vli := BoxXi.filter fun ξ => LinearIndependent ℚ (fun i : Fin (d + 1) => fun r : Fin D => (ξ i r : ℚ))
  let BadB : Finset (Fin D → ZMod P) := (Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
    ∃ diff ∈ Finset.Ico 1 N, ∃ ξ ∈ Vli,
      ∀ i : Fin (d + 1), torusNorm1 P ((diff : ZMod P) * torusDot (ξ i) θ) < (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)
  have hBadB_lt : (BadB.card : ℝ) < (1 / 4 : ℝ) * (P : ℝ) ^ D := by
    have hsub : BadB ⊆ (Finset.Ico 1 N).biUnion fun diff => Vli.biUnion fun ξ =>
        (Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
          ∀ i : Fin (d + 1), torusNorm1 P ((diff : ZMod P) * torusDot (ξ i) θ) ≤ (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ) := by
      intro θ hθ
      obtain ⟨diff, hdiff, ξ, hξ, hall⟩ := (Finset.mem_filter.mp hθ).2
      exact Finset.mem_biUnion.mpr ⟨diff, hdiff, Finset.mem_biUnion.mpr ⟨ξ, hξ,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => le_of_lt (hall i)⟩⟩⟩
    have hsingle : ∀ diff ∈ Finset.Ico 1 N, ∀ ξ ∈ Vli,
        (((Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
            ∀ i : Fin (d + 1), torusNorm1 P ((diff : ZMod P) * torusDot (ξ i) θ) ≤ (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)).card : ℝ) ≤
          ((3 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)) ^ (d + 1) * (P : ℝ) ^ D := by
      intro diff hdiff ξ hξ
      rw [Finset.mem_Ico] at hdiff
      have hne0 : (diff : ZMod P) ≠ 0 := hdiff_ne0 diff hdiff.1 hdiff.2
      have hli := (Finset.mem_filter.mp hξ).2
      have hξ_bnd : ∀ i r, |ξ i r| ≤ (k : ℤ) := fun i r =>
        abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hξ).1 i) r))
      obtain ⟨_, hfib⟩ := card_fiber_linearMap_of_linIndep (B := k) (P := P) ξ hli hξ_bnd hP_fib
      let φ : (Fin D → ZMod P) →ₗ[ZMod P] (Fin (d + 1) → ZMod P) :=
        { toFun := fun θ i => torusDot (ξ i) θ
          map_add' := fun a b => by ext i; exact torusDot_add_right (ξ i) a b
          map_smul' := fun c a => by ext i; exact torusDot_smul_right (ξ i) c a }
      let Small1 : Finset (ZMod P) := (Finset.univ : Finset (ZMod P)).filter fun t =>
        torusNorm1 P ((diff : ZMod P) * t) ≤ (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)
      let Target : Finset (Fin (d + 1) → ZMod P) := Fintype.piFinset fun _ => Small1
      have hcard_eq : ((Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
            ∀ i : Fin (d + 1), torusNorm1 P ((diff : ZMod P) * torusDot (ξ i) θ) ≤ (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)).card =
          Small1.card ^ (d + 1) * P ^ (D - (d + 1)) := by
        have hpart := Finset.card_eq_sum_card_fiberwise (f := fun θ => φ θ)
          (s := (Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
            ∀ i : Fin (d + 1), torusNorm1 P ((diff : ZMod P) * torusDot (ξ i) θ) ≤ (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ))
          (t := Target) (fun θ hθ => by
            rw [Finset.mem_coe, Fintype.mem_piFinset]
            intro i; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hθ).2 i⟩)
        rw [hpart]
        have hterm : ∀ y ∈ Target,
            (((Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
              ∀ i : Fin (d + 1), torusNorm1 P ((diff : ZMod P) * torusDot (ξ i) θ) ≤ (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)).filter
              (fun θ => φ θ = y)).card = P ^ (D - (d + 1)) := by
          intro y hy
          have heq_f : ((Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
              ∀ i : Fin (d + 1), torusNorm1 P ((diff : ZMod P) * torusDot (ξ i) θ) ≤ (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)).filter
              (fun θ => φ θ = y) =
              (Finset.univ : Finset (Fin D → ZMod P)).filter (fun θ => φ θ = y) := by
            ext θ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
            have hyi := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i)).2
            have hθi : torusDot (ξ i) θ = y i := congrFun h i
            rwa [hθi]
          rw [heq_f]; exact hfib y
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Fintype.card_piFinset_const]
      have hSmall1_le : (Small1.card : ℝ) ≤ ((3 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)) * (P : ℝ) := by
        have hbij : Small1.card = ((Finset.univ : Finset (ZMod P)).filter fun t =>
            torusNorm1 P t ≤ (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)).card := by
          refine Finset.card_bij (fun t _ => (diff : ZMod P) * t) ?_ ?_ ?_
          · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
          · intro t₁ _ t₂ _ heq; exact mul_left_cancel₀ hne0 heq
          · intro u hu
            refine ⟨(diff : ZMod P)⁻¹ * u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [← mul_assoc, mul_inv_cancel₀ hne0, one_mul]; exact (Finset.mem_filter.mp hu).2
            · rw [← mul_assoc, mul_inv_cancel₀ hne0, one_mul]
        rw [hbij]
        have hb := card_small_ball_ZMod (P := P) ((1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)) (by positivity)
        have h1le : (1 : ℝ) ≤ (P : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ) := by
          rw [one_le_div (by positivity)]
          have hP_tau' : 10 * D ^ (1500 * d) < P := hP_tau
          exact_mod_cast (show D ^ (1500 * d) ≤ P by omega)
        ring_nf at h1le hb ⊢; linarith
      rw [hcard_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
      have hd1_le : d + 1 ≤ D := by dsimp [D]; omega
      calc (Small1.card : ℝ) ^ (d + 1) * (P : ℝ) ^ (D - (d + 1))
          ≤ (((3 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)) * (P : ℝ)) ^ (d + 1) * (P : ℝ) ^ (D - (d + 1)) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hSmall1_le (d + 1)) (by positivity)
        _ = ((3 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)) ^ (d + 1) * ((P : ℝ) ^ (d + 1) * (P : ℝ) ^ (D - (d + 1))) := by
            rw [mul_pow]; ring
        _ = ((3 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)) ^ (d + 1) * (P : ℝ) ^ D := by
            rw [← pow_add, Nat.add_sub_of_le hd1_le]
    have hVli_card : (Vli.card : ℝ) ≤ (D : ℝ) ^ (1400 * d ^ 2) := by
      have h1 : Vli.card ≤ BoxXi.card := Finset.card_filter_le _ _
      have h2 : BoxXi.card = (2 * k + 1) ^ (D * (d + 1)) := by
        dsimp [BoxXi]
        rw [Fintype.card_piFinset_const, Fintype.card_piFinset_const, Int.card_Icc]
        have heq : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
        rw [heq, ← pow_mul]
      have hbase : ((2 * k + 1 : ℕ) : ℝ) ≤ (D : ℝ) ^ 13 := by
        have h3 : 2 * D ^ 12 + 1 ≤ D * D ^ 12 := by
          have : 3 ≤ D := by omega
          have : 1 ≤ D ^ 12 := pow_pos hD_pos 12
          nlinarith
        have h4 : D * D ^ 12 = D ^ 13 := by ring
        exact_mod_cast (h4 ▸ h3)
      calc (Vli.card : ℝ) ≤ (BoxXi.card : ℝ) := by exact_mod_cast h1
        _ = ((2 * k + 1 : ℕ) : ℝ) ^ (D * (d + 1)) := by rw [h2, Nat.cast_pow]
        _ ≤ ((D : ℝ) ^ 13) ^ (D * (d + 1)) := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _
        _ = (D : ℝ) ^ (13 * (D * (d + 1))) := by rw [← pow_mul]
        _ ≤ (D : ℝ) ^ (1400 * d ^ 2) := by
            refine pow_le_pow_right₀ (by exact_mod_cast hD_pos) ?_
            have hDeq : D = 100 * d := rfl
            nlinarith
    have hsum : (BadB.card : ℝ) ≤ (N : ℝ) * (Vli.card : ℝ) *
        (((3 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)) ^ (d + 1) * (P : ℝ) ^ D) := by
      have h1 : (BadB.card : ℝ) ≤ ∑ diff ∈ Finset.Ico 1 N, ∑ ξ ∈ Vli,
          (((Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
            ∀ i : Fin (d + 1), torusNorm1 P ((diff : ZMod P) * torusDot (ξ i) θ) ≤ (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)).card : ℝ) := by
        have hnat : BadB.card ≤ ∑ diff ∈ Finset.Ico 1 N, ∑ ξ ∈ Vli,
            ((Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
              ∀ i : Fin (d + 1), torusNorm1 P ((diff : ZMod P) * torusDot (ξ i) θ) ≤ (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)).card := by
          calc BadB.card
              ≤ ((Finset.Ico 1 N).biUnion fun diff => Vli.biUnion fun ξ =>
                  (Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
                    ∀ i : Fin (d + 1), torusNorm1 P ((diff : ZMod P) * torusDot (ξ i) θ) ≤ (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)).card :=
                  Finset.card_le_card hsub
            _ ≤ ∑ diff ∈ Finset.Ico 1 N, (Vli.biUnion fun ξ =>
                  (Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
                    ∀ i : Fin (d + 1), torusNorm1 P ((diff : ZMod P) * torusDot (ξ i) θ) ≤ (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)).card :=
                  Finset.card_biUnion_le
            _ ≤ ∑ diff ∈ Finset.Ico 1 N, ∑ ξ ∈ Vli,
                  ((Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
                    ∀ i : Fin (d + 1), torusNorm1 P ((diff : ZMod P) * torusDot (ξ i) θ) ≤ (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)).card :=
                  Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        exact_mod_cast hnat
      have h2 : ∑ diff ∈ Finset.Ico 1 N, ∑ ξ ∈ Vli,
          (((Finset.univ : Finset (Fin D → ZMod P)).filter fun θ =>
            ∀ i : Fin (d + 1), torusNorm1 P ((diff : ZMod P) * torusDot (ξ i) θ) ≤ (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)).card : ℝ) ≤
          ((Finset.Ico 1 N).card : ℝ) * ((Vli.card : ℝ) * (((3 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)) ^ (d + 1) * (P : ℝ) ^ D)) := by
        calc _ ≤ ∑ _diff ∈ Finset.Ico 1 N, ∑ _ξ ∈ Vli, (((3 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)) ^ (d + 1) * (P : ℝ) ^ D) :=
              Finset.sum_le_sum fun diff hdiff => Finset.sum_le_sum fun ξ hξ => hsingle diff hdiff ξ hξ
          _ = ((Finset.Ico 1 N).card : ℝ) * ((Vli.card : ℝ) * _) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
      have hIco : ((Finset.Ico 1 N).card : ℝ) ≤ (N : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le N 1
      have h3 := (h1.trans h2).trans (mul_le_mul_of_nonneg_right hIco (by positivity))
      linarith
    have hratio : (N : ℝ) * (D : ℝ) ^ (1400 * d ^ 2) * ((3 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)) ^ (d + 1) < 1 / 4 := by
      have h3 : (3 : ℝ) ^ (d + 1) ≤ (D : ℝ) ^ (d + 1) :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (show 3 ≤ D by omega)) (d + 1)
      have hN_eq : (N : ℝ) = (D : ℝ) ^ (50 * d ^ 2) := by dsimp [N]; push_cast; rfl
      have hden : (((D ^ (1500 * d) : ℕ) : ℝ)) ^ (d + 1) = (D : ℝ) ^ (1500 * d * (d + 1)) := by
        push_cast; rw [← pow_mul]
      rw [div_pow, hN_eq, hden, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h4 : (4 : ℝ) < (D : ℝ) := by exact_mod_cast (show 4 < D by omega)
      calc (D : ℝ) ^ (50 * d ^ 2) * (D : ℝ) ^ (1400 * d ^ 2) * (3 : ℝ) ^ (d + 1) * 4
          ≤ (D : ℝ) ^ (50 * d ^ 2) * (D : ℝ) ^ (1400 * d ^ 2) * (D : ℝ) ^ (d + 1) * 4 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) (by norm_num)
        _ < (D : ℝ) ^ (50 * d ^ 2) * (D : ℝ) ^ (1400 * d ^ 2) * (D : ℝ) ^ (d + 1) * (D : ℝ) :=
            mul_lt_mul_of_pos_left h4 (by positivity)
        _ = (D : ℝ) ^ (50 * d ^ 2 + 1400 * d ^ 2 + (d + 1) + 1) := by rw [← pow_add, ← pow_add, ← pow_succ]
        _ ≤ 1 * (D : ℝ) ^ (1500 * d * (d + 1)) := by
            rw [one_mul]; refine pow_le_pow_right₀ (by exact_mod_cast hD_pos) ?_
            nlinarith
    have hPD_pos : (0 : ℝ) < (P : ℝ) ^ D := pow_pos hP_pos D
    have hstep : (N : ℝ) * (Vli.card : ℝ) * (((3 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)) ^ (d + 1) * (P : ℝ) ^ D) ≤
        ((N : ℝ) * (D : ℝ) ^ (1400 * d ^ 2) * ((3 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)) ^ (d + 1)) * (P : ℝ) ^ D := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hVli_card
        (by positivity : 0 ≤ ((3 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)) ^ (d + 1) * (P : ℝ) ^ D)) (Nat.cast_nonneg N)
      linarith
    calc (BadB.card : ℝ)
        ≤ ((N : ℝ) * (D : ℝ) ^ (1400 * d ^ 2) * ((3 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)) ^ (d + 1)) * (P : ℝ) ^ D :=
          hsum.trans hstep
      _ < (1 / 4 : ℝ) * (P : ℝ) ^ D := mul_lt_mul_of_pos_right hratio hPD_pos
  -- Pick `θ ∉ BadA ∪ BadB`!
  have hcard_lt : (BadA ∪ BadB).card < (Finset.univ : Finset (Fin D → ZMod P)).card := by
    have hR : ((BadA ∪ BadB).card : ℝ) < (P : ℝ) ^ D := by
      have hu : ((BadA ∪ BadB).card : ℝ) ≤ (BadA.card : ℝ) + (BadB.card : ℝ) := by
        exact_mod_cast Finset.card_union_le BadA BadB
      have hPD_pos : (0 : ℝ) < (P : ℝ) ^ D := pow_pos hP_pos D
      linarith
    have huniv : ((Finset.univ : Finset (Fin D → ZMod P)).card : ℝ) = (P : ℝ) ^ D := by
      simp
    exact_mod_cast (huniv ▸ hR)
  obtain ⟨θ, _, hθ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨θ, ?_, ?_⟩
  · intro diff h1 hN
    by_contra hlt; push Not at hlt
    exact hθ_not (Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ θ, diff, h1, hN, hlt⟩))
  · intro diff h1 hN ξ hli hξ
    by_contra hall; push Not at hall
    have hmemV : ξ ∈ Vli := Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Fintype.mem_piFinset.mpr fun r => Finset.mem_Icc.mpr (abs_le.mp (hξ i r)), hli⟩
    exact hθ_not (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ θ, diff, Finset.mem_Ico.mpr ⟨h1, hN⟩, ξ, hmemV, hall⟩))

set_option maxHeartbeats 400000 in
/-- **Section 5 (`red_AP_hits_Y_shells`, Hunter `arXiv:2111.01099`)**:
Given well-distributed centers `x` (Prop 2.1) and a Diophantine rotation `θ` (Section 4),
for ANY arithmetic progression `{a + t * diff : t < X}` (`1 ≤ diff < N`) and EVERY block
`y : Fin Y`, there exist `j : Fin S_size` and `t < X` such that `(a + t * diff) • θ - x y j`
lands inside the shell annulus `(ρ / 2)^2 ≤ torusEuclidSq < ρ^2`. -/
private lemma red_AP_hits_Y_shells {s P : ℕ} [Fact (Nat.Prime P)] (hs : 200 ≤ s) (hodd : P % 2 = 1)
    (hP_tau : 10 * (100 * s ^ 2) ^ (1500 * s ^ 2) < P)
    (x : Fin ((100 * s ^ 2) ^ (4 * s ^ 2)) → Fin ((100 * s ^ 2) ^ (100 * s ^ 2)) → Fin (100 * s ^ 2) → ZMod P)
    (θ : Fin (100 * s ^ 2) → ZMod P)
    (hx2 : ∀ (m : ℕ), m ≤ s ^ 2 →
      ∀ (v : Fin m → Fin (100 * s ^ 2) → ℤ),
        LinearIndependent ℚ (fun i : Fin m => fun r : Fin (100 * s ^ 2) => (v i r : ℚ)) →
        (∀ i r, |v i r| ≤ (((100 * s ^ 2) ^ 12 : ℕ) : ℤ)) →
        ∀ (xstar : Fin (100 * s ^ 2) → ZMod P) (y : Fin ((100 * s ^ 2) ^ (4 * s ^ 2))),
          ∃ (j : Fin ((100 * s ^ 2) ^ (100 * s ^ 2))) (u : Fin (100 * s ^ 2) → ZMod P),
            torusEuclidSq P u < ((1 : ℝ) / ((10 * (100 * s ^ 2) ^ 4 : ℕ) : ℝ)) ^ 2 ∧
            ∀ (ξ : Fin (100 * s ^ 2) → ℤ),
              (∃ c : Fin m → ℚ, ∀ r, (ξ r : ℚ) = ∑ i : Fin m, c i * (v i r : ℚ)) →
              (∀ r, |ξ r| ≤ (((100 * s ^ 2) ^ 12 : ℕ) : ℤ)) →
              torusNorm1 P (torusDot ξ (x y j + u - xstar)) < 1 / 100)
    (hθ_B : ∀ diff : ℕ, 1 ≤ diff → diff < (100 * s ^ 2) ^ (50 * (s ^ 2) ^ 2) →
      ∀ ξ : Fin (s ^ 2 + 1) → Fin (100 * s ^ 2) → ℤ,
        LinearIndependent ℚ (fun i : Fin (s ^ 2 + 1) => fun r : Fin (100 * s ^ 2) => (ξ i r : ℚ)) →
        (∀ i r, |ξ i r| ≤ (((100 * s ^ 2) ^ 12 : ℕ) : ℤ)) →
        ∃ i : Fin (s ^ 2 + 1), (1 : ℝ) / (((100 * s ^ 2) ^ (1500 * s ^ 2) : ℕ) : ℝ) ≤
          torusNorm1 P ((diff : ZMod P) * torusDot (ξ i) θ))
    {a diff : ℕ} (hdiff1 : 1 ≤ diff) (hdiffN : diff < (100 * s ^ 2) ^ (50 * (s ^ 2) ^ 2))
    (y : Fin ((100 * s ^ 2) ^ (4 * s ^ 2))) :
    let d : ℕ := s ^ 2
    let D : ℕ := 100 * d
    let X : ℕ := D ^ (2200 * d)
    let ρ : ℝ := 1 / ((D ^ 4 : ℕ) : ℝ)
    ∃ (j : Fin (D ^ (100 * d))) (t : Fin X),
      (ρ / 2) ^ 2 ≤ torusEuclidSq P (((a + t.val * diff : ℕ) : ZMod P) • θ - x y j) ∧
      torusEuclidSq P (((a + t.val * diff : ℕ) : ZMod P) • θ - x y j) < ρ ^ 2 := by
  intro d D X ρ
  classical
  have hd_ge : 40000 ≤ d := by dsimp [d]; nlinarith
  have hD_ge : 4000000 ≤ D := by dsimp [D]; omega
  have hD_pos : 0 < D := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime P).pos
  have hP_tau' : 10 * D ^ (1500 * d) < P := hP_tau
  let k : ℕ := D ^ 12
  have hP_chi : 100 * (100 * s ^ 2) ^ 12 < P := by
    have h1 : D ^ 12 ≤ D ^ (1500 * d) := Nat.pow_le_pow_right hD_pos (by omega)
    have h2 : 100 * D ^ 12 ≤ 10 * D ^ (1500 * d) := by
      have h3 : 10 * D ^ 12 ≤ D ^ (1500 * d) := by
        calc 10 * D ^ 12 ≤ D * D ^ 12 := Nat.mul_le_mul_right _ (by omega)
          _ = D ^ 13 := by ring
          _ ≤ D ^ (1500 * d) := Nat.pow_le_pow_right hD_pos (by omega)
      omega
    exact lt_of_le_of_lt h2 hP_tau'
  have hX_ge : 10 ≤ X := le_trans (by omega : 10 ≤ D) (Nat.le_self_pow (by omega) D)
  -- Obtain Fourier kernels `w` (`con_w`) and `χ` (`con_chi`)!
  obtain ⟨w, w_hat, hw_nn, hw_supp, hwh_nn, hwh_sum, hwh_ft, hwh_dec⟩ := con_w (X := X) (P := P) hX_ge
  obtain ⟨χ, χ_hat, hχ_out, hχh_nn, _hχh_supp, hχh_0, hχh_le3, hχ_ft⟩ := con_chi (s := s) (P := P) hs hP_chi
  -- Step 1: Extract a maximal `ℚ`-linearly independent subset `v : Fin m → [-k, k]^D` (`m ≤ d`)
  -- of the resonant frequencies `Λ := {ξ ∈ [-k, k]^D | ‖diff * (ξ · θ)‖_𝕋 < 1 / D^{1500 d}}`!
  let box_k : Finset (Fin D → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(k : ℤ)) (k : ℤ)
  let Λ (ξ : Fin D → ℤ) : Prop :=
    (∀ r, |ξ r| ≤ (k : ℤ)) ∧
    torusNorm1 P ((diff : ZMod P) * torusDot ξ θ) < (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)
  let HasLI (m : ℕ) : Prop :=
    ∃ v : Fin m → Fin D → ℤ, (∀ i, Λ (v i)) ∧ LinearIndependent ℚ (fun i : Fin m => fun r : Fin D => (v i r : ℚ))
  have hHasLI0 : HasLI 0 := ⟨Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type⟩
  let m : ℕ := Nat.findGreatest HasLI d
  have hmd : m ≤ d := Nat.findGreatest_le d
  have hm_ex : HasLI m := Nat.findGreatest_spec (Nat.zero_le d) hHasLI0
  obtain ⟨v, hv_Λ, hv_li⟩ := hm_ex
  have hΛ_span : ∀ ξ : Fin D → ℤ, Λ ξ → ∃ c : Fin m → ℚ, ∀ r, (ξ r : ℚ) = ∑ i : Fin m, c i * (v i r : ℚ) := by
    intro ξ hξ
    by_contra hnot
    -- Append `ξ` to `v` to obtain `m + 1` linearly independent vectors in `Λ`!
    let v' : Fin (m + 1) → Fin D → ℤ := Fin.snoc v ξ
    have hv'_Λ : ∀ i : Fin (m + 1), Λ (v' i) := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [v'] using hξ
      · intro j; simpa [v'] using hv_Λ j
    have hv'_li : LinearIndependent ℚ (fun i : Fin (m + 1) => fun r : Fin D => (v' i r : ℚ)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsplit : ∑ i : Fin m, g (Fin.castSucc i) • (fun r : Fin D => (v i r : ℚ)) +
          g (Fin.last m) • (fun r : Fin D => (ξ r : ℚ)) = 0 := by
        rw [Fin.sum_univ_castSucc] at hg
        simpa [v', Fin.snoc_castSucc, Fin.snoc_last] using hg
      have hlast0 : g (Fin.last m) = 0 := by
        by_contra hne
        apply hnot
        refine ⟨fun i => -(g (Fin.castSucc i) / g (Fin.last m)), fun r => ?_⟩
        have hr := congrFun hsplit r
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
        have h1 : g (Fin.last m) * (ξ r : ℚ) = -(∑ i : Fin m, g (Fin.castSucc i) * (v i r : ℚ)) := by linarith
        have h2 : (ξ r : ℚ) = -(∑ i : Fin m, g (Fin.castSucc i) * (v i r : ℚ)) / g (Fin.last m) :=
          eq_div_of_mul_eq hne (by linarith)
        rw [h2, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hlast0, zero_smul, add_zero] at hsplit
      have hcast0 := (Fintype.linearIndependent_iff.mp hv_li) (fun i => g (Fin.castSucc i)) hsplit
      intro i
      refine Fin.lastCases hlast0 hcast0 i
    by_cases hlt : m < d
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) (Nat.succ_le_of_lt hlt) ⟨v', hv'_Λ, hv'_li⟩
    · have hmeq : m + 1 = d + 1 := by omega
      let v'' : Fin (d + 1) → Fin D → ℤ := fun i => v' (Fin.cast hmeq.symm i)
      have hv''_li : LinearIndependent ℚ (fun i : Fin (d + 1) => fun r : Fin D => (v'' i r : ℚ)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hg' : ∑ i : Fin (m + 1), g (Fin.cast hmeq i) • (fun r : Fin D => (v' i r : ℚ)) = 0 := by
          rw [← hg]
          refine (Fintype.sum_equiv (Fin.castOrderIso hmeq).toEquiv _ _ fun i => ?_)
          simp [v'']
        have h0 := (Fintype.linearIndependent_iff.mp hv'_li) _ hg'
        intro i
        simpa using h0 (Fin.cast hmeq.symm i)
      obtain ⟨i, hi⟩ := hθ_B diff hdiff1 hdiffN v'' hv''_li (fun i r => (hv'_Λ (Fin.cast hmeq.symm i)).1 r)
      linarith [(hv'_Λ (Fin.cast hmeq.symm i)).2]
  -- Step 2: Build the coordinate-0 shell offset `v₀` with `‖v₀ 0‖_𝕋 ∈ (3 ρ / 4 - ρ / 20, 3 ρ / 4]`!
  let q₀ : ℕ := 3 * P / (4 * D ^ 4)
  let v₀ : Fin D → ZMod P := fun i => if i.val = 0 then (q₀ : ZMod P) else 0
  have hv₀_0 : (3 / 4 : ℝ) * ρ - ρ / 20 < torusNorm1 P (v₀ ⟨0, hD_pos⟩) ∧
      torusNorm1 P (v₀ ⟨0, hD_pos⟩) ≤ (3 / 4 : ℝ) * ρ := by
    have h4D4_pos : 0 < 4 * D ^ 4 := by positivity
    have hq_mul : q₀ * (4 * D ^ 4) ≤ 3 * P := Nat.div_mul_le_self (3 * P) (4 * D ^ 4)
    have hq_lt : 3 * P < (q₀ + 1) * (4 * D ^ 4) := by
      have := Nat.lt_mul_div_succ (3 * P) h4D4_pos
      dsimp [q₀]; linarith
    have h2q : 2 * (q₀ : ℤ) < (P : ℤ) := by
      have hD4_ge : 10 ≤ D ^ 4 := le_trans (by omega : 10 ≤ D) (Nat.le_self_pow (by omega) D)
      have : q₀ * 40 ≤ 3 * P := le_trans (Nat.mul_le_mul_left q₀ (by omega : 40 ≤ 4 * D ^ 4)) hq_mul
      omega
    have hbal : balRep P (v₀ ⟨0, hD_pos⟩) = (q₀ : ℤ) := by
      simp only [v₀, ↓reduceIte]
      have hcast : (q₀ : ZMod P) = ((q₀ : ℤ) : ZMod P) := by push_cast; rfl
      rw [hcast, balRep_intCast (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact h2q)]
    have htn : torusNorm1 P (v₀ ⟨0, hD_pos⟩) = (q₀ : ℝ) / (P : ℝ) := by
      change |(balRep P (v₀ ⟨0, hD_pos⟩) : ℝ)| / (P : ℝ) = _
      rw [hbal, abs_of_nonneg (Nat.cast_nonneg _)]; push_cast; rfl
    rw [htn]
    have h20 : 20 * D ^ 4 < P := by
      have h1 : 20 * D ^ 4 ≤ 10 * D ^ (1500 * d) := by
        have h2 : 2 * D ^ 4 ≤ D ^ (1500 * d) := by
          calc 2 * D ^ 4 ≤ D * D ^ 4 := Nat.mul_le_mul_right _ (by omega)
            _ = D ^ 5 := by ring
            _ ≤ D ^ (1500 * d) := Nat.pow_le_pow_right hD_pos (by omega)
        omega
      exact lt_of_le_of_lt h1 hP_tau'
    have h1P : 1 / (P : ℝ) < ρ / 20 := by
      dsimp [ρ]; rw [div_div, div_lt_div_iff₀ hP_pos (by positivity)]
      exact_mod_cast (by linarith : 1 * (D ^ 4 * 20) < 1 * P)
    have hqR_hi : (q₀ : ℝ) * (4 * ((D ^ 4 : ℕ) : ℝ)) ≤ 3 * (P : ℝ) := by exact_mod_cast hq_mul
    have hqR_lo : 3 * (P : ℝ) < ((q₀ : ℝ) + 1) * (4 * ((D ^ 4 : ℕ) : ℝ)) := by exact_mod_cast hq_lt
    have h4D4R : (0 : ℝ) < 4 * ((D ^ 4 : ℕ) : ℝ) := by positivity
    constructor
    · have h1 : (3 / 4 : ℝ) * ρ - 1 / (P : ℝ) < (q₀ : ℝ) / (P : ℝ) := by
        dsimp [ρ]
        have : (3 / 4 : ℝ) * (1 / ((D ^ 4 : ℕ) : ℝ)) - 1 / (P : ℝ) =
            (3 * (P : ℝ) - 4 * ((D ^ 4 : ℕ) : ℝ)) / ((P : ℝ) * (4 * ((D ^ 4 : ℕ) : ℝ))) := by field_simp
        rw [this, div_lt_div_iff₀ (mul_pos hP_pos h4D4R) hP_pos]
        nlinarith
      linarith
    · dsimp [ρ]
      rw [show (3 / 4 : ℝ) * (1 / ((D ^ 4 : ℕ) : ℝ)) = 3 / (4 * ((D ^ 4 : ℕ) : ℝ)) by ring,
        div_le_div_iff₀ hP_pos h4D4R]
      linarith
  -- Step 3: Apply Proposition 2.1 Condition 2 to `xstar := a' • θ - v₀` where `a' = a + (X / 2) * diff`!
  let a' : ℕ := a + (X / 2) * diff
  let xstar : Fin D → ZMod P := (a' : ZMod P) • θ - v₀
  obtain ⟨j, u, hu_sq, hu_dot⟩ := hx2 m hmd v hv_li (fun i r => (hv_Λ i).1 r) xstar y
  -- Step 4: Fourier positivity for `S := ∑_{n ∈ [-X/5, X/5]} w(n) * χ((a' + n * diff) • θ - (x y j + v₀ + u)) > 0`!
  let center : Fin D → ZMod P := x y j + v₀ + u
  let I_X : Finset ℤ := Finset.Icc (-(X / 5 : ℤ)) (X / 5 : ℤ)
  have hS_pos : 0 < ∑ n ∈ I_X, w n * χ ((((a' : ℤ) + n * (diff : ℤ) : ℤ) : ZMod P) • θ - center) := by
    -- Exact complex Fourier identity:
    have hSC : ((∑ n ∈ I_X, w n * χ ((((a' : ℤ) + n * (diff : ℤ) : ℤ) : ZMod P) • θ - center) : ℝ) : ℂ) =
        ∑ ξ ∈ box_k, (χ_hat ξ : ℂ) * (w_hat ((diff : ZMod P) * torusDot ξ θ) : ℂ) *
          eP P (torusDot ξ ((a' : ZMod P) • θ - center)) := by
      push_cast
      have hrew : ∀ n ∈ I_X,
          (w n : ℂ) * (χ (((a' : ZMod P) + (n : ZMod P) * (diff : ZMod P)) • θ - center) : ℂ) =
          ∑ ξ ∈ box_k, (χ_hat ξ : ℂ) * ((w n : ℂ) * eP P ((n : ZMod P) * ((diff : ZMod P) * torusDot ξ θ))) *
            eP P (torusDot ξ ((a' : ZMod P) • θ - center)) := by
        intro n _
        rw [hχ_ft, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        have hdot : torusDot ξ (((a' : ZMod P) + (n : ZMod P) * (diff : ZMod P)) • θ - center) =
            (n : ZMod P) * ((diff : ZMod P) * torusDot ξ θ) + torusDot ξ ((a' : ZMod P) • θ - center) := by
          have hvec : ((a' : ZMod P) + (n : ZMod P) * (diff : ZMod P)) • θ - center =
              ((n : ZMod P) * (diff : ZMod P)) • θ + ((a' : ZMod P) • θ - center) := by
            ext r; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hvec, torusDot_add_right, torusDot_smul_right]; ring
        rw [hdot, eP_add]; ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have hfac : ∑ n ∈ I_X, (χ_hat ξ : ℂ) * ((w n : ℂ) * eP P ((n : ZMod P) * ((diff : ZMod P) * torusDot ξ θ))) *
            eP P (torusDot ξ ((a' : ZMod P) • θ - center)) =
          (χ_hat ξ : ℂ) * (∑ n ∈ I_X, (w n : ℂ) * eP P ((n : ZMod P) * ((diff : ZMod P) * torusDot ξ θ))) *
            eP P (torusDot ξ ((a' : ZMod P) • θ - center)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfac, hwh_ft]
    -- Take real parts!
    have hSR : ∑ n ∈ I_X, w n * χ ((((a' : ℤ) + n * (diff : ℤ) : ℤ) : ZMod P) • θ - center) =
        ∑ ξ ∈ box_k, χ_hat ξ * w_hat ((diff : ZMod P) * torusDot ξ θ) *
          (eP P (torusDot ξ ((a' : ZMod P) • θ - center))).re := by
      have hre := congrArg Complex.re hSC
      rw [Complex.ofReal_re, Complex.re_sum] at hre
      rw [hre]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [show (χ_hat ξ : ℂ) * (w_hat ((diff : ZMod P) * torusDot ξ θ) : ℂ) =
          ((χ_hat ξ * w_hat ((diff : ZMod P) * torusDot ξ θ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    rw [hSR]
    -- Split `box_k` into `ξ = 0`, resonant `ξ ∈ box_k \ {0}` with `Λ ξ`, and non-resonant `¬ Λ ξ`!
    have h0_mem : (0 : Fin D → ℤ) ∈ box_k := Fintype.mem_piFinset.mpr fun _ => by simp
    have hterm0 : χ_hat 0 * w_hat ((diff : ZMod P) * torusDot 0 θ) *
        (eP P (torusDot 0 ((a' : ZMod P) • θ - center))).re ≥ (X : ℝ) := by
      rw [hχh_0, torusDot_zero_left, torusDot_zero_left, mul_zero, eP_zero, Complex.one_re, one_mul, mul_one]
      have hw0 : (w_hat 0 : ℂ) = ((∑ n ∈ I_X, w n : ℝ) : ℂ) := by
        rw [← hwh_ft 0]; push_cast
        refine Finset.sum_congr rfl fun n _ => by rw [mul_zero, eP_zero, mul_one]
      have hw0R : w_hat 0 = ∑ n ∈ I_X, w n := Complex.ofReal_injective hw0
      rw [hw0R]; exact hwh_sum
    -- Every resonant `ξ ∈ box_k` has nonnegative real part `≥ 0`!
    have hterm_res : ∀ ξ ∈ box_k, Λ ξ →
        0 ≤ χ_hat ξ * w_hat ((diff : ZMod P) * torusDot ξ θ) *
          (eP P (torusDot ξ ((a' : ZMod P) • θ - center))).re := by
      intro ξ hξ hΛξ
      have hre_pos : 0 ≤ (eP P (torusDot ξ ((a' : ZMod P) • θ - center))).re := by
        rw [eP_re_balRep]
        have hdot_lt : torusNorm1 P (torusDot ξ ((a' : ZMod P) • θ - center)) < 1 / 100 := by
          have hdot_eq : torusDot ξ ((a' : ZMod P) • θ - center) = torusDot (-ξ) (x y j + u - xstar) := by
            dsimp [torusDot, center, xstar]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [Int.cast_neg]
            ring
          rw [hdot_eq]
          obtain ⟨c, hc⟩ := hΛ_span ξ hΛξ
          refine hu_dot (-ξ) ⟨fun i => -c i, fun r => ?_⟩
            (fun r => by simp only [Pi.neg_apply, abs_neg]; exact hΛξ.1 r)
          simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, hc r]
        have harg_abs : |2 * Real.pi * (balRep P (torusDot ξ ((a' : ZMod P) • θ - center)) : ℝ) / (P : ℝ)| <
            Real.pi / 2 := by
          have h1 : |(balRep P (torusDot ξ ((a' : ZMod P) • θ - center)) : ℝ)| / (P : ℝ) < 1 / 100 := hdot_lt
          rw [show 2 * Real.pi * (balRep P (torusDot ξ ((a' : ZMod P) • θ - center)) : ℝ) / (P : ℝ) =
              2 * Real.pi * ((balRep P (torusDot ξ ((a' : ZMod P) • θ - center)) : ℝ) / (P : ℝ)) by ring,
            abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_div, abs_of_pos hP_pos]
          nlinarith [Real.pi_pos]
        rw [abs_lt] at harg_abs
        exact le_of_lt (Real.cos_pos_of_mem_Ioo harg_abs)
      exact mul_nonneg (mul_nonneg (hχh_nn ξ) (hwh_nn _)) hre_pos
    -- Every non-resonant `ξ ∈ box_k` has magnitude `≤ 3 * 128 * D^{3000 d} / X`!
    have hterm_nonres : ∀ ξ ∈ box_k, ¬ Λ ξ →
        -((384 : ℝ) * ((D ^ (3000 * d) : ℕ) : ℝ) / (X : ℝ)) ≤
          χ_hat ξ * w_hat ((diff : ZMod P) * torusDot ξ θ) *
            (eP P (torusDot ξ ((a' : ZMod P) • θ - center))).re := by
      intro ξ hξ hnot
      have hξ_bnd : ∀ r, |ξ r| ≤ (k : ℤ) := fun r =>
        abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hξ r))
      have hge : (1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ) ≤ torusNorm1 P ((diff : ZMod P) * torusDot ξ θ) := by
        by_contra hlt; push Not at hlt; exact hnot ⟨hξ_bnd, hlt⟩
      have hβ_ne0 : (diff : ZMod P) * torusDot ξ θ ≠ 0 := by
        intro h0; rw [h0, torusNorm1_zero] at hge
        have : (0 : ℝ) < 1 / ((D ^ (1500 * d) : ℕ) : ℝ) := by positivity
        linarith
      have hwh_le : w_hat ((diff : ZMod P) * torusDot ξ θ) ≤
          128 * ((D ^ (3000 * d) : ℕ) : ℝ) / (X : ℝ) := by
        have hd := hwh_dec _ hβ_ne0
        have hsq : ((1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)) ^ 2 ≤
            (torusNorm1 P ((diff : ZMod P) * torusDot ξ θ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hge 2
        have hinv : ((torusNorm1 P ((diff : ZMod P) * torusDot ξ θ)) ^ 2)⁻¹ ≤
            ((D ^ (3000 * d) : ℕ) : ℝ) := by
          have h1 : (((1 : ℝ) / ((D ^ (1500 * d) : ℕ) : ℝ)) ^ 2)⁻¹ = ((D ^ (3000 * d) : ℕ) : ℝ) := by
            have hpow : (D ^ (1500 * d)) ^ 2 = D ^ (3000 * d) := by rw [← pow_mul]; congr 1; ring
            rw [div_pow, one_pow, inv_div, div_one]; exact_mod_cast hpow
          rw [← h1]
          exact inv_anti₀ (by positivity) hsq
        have h2 : 128 / ((X : ℝ) * (torusNorm1 P ((diff : ZMod P) * torusDot ξ θ)) ^ 2) ≤
            128 * ((D ^ (3000 * d) : ℕ) : ℝ) / (X : ℝ) := by
          have hlhs : 128 / ((X : ℝ) * (torusNorm1 P ((diff : ZMod P) * torusDot ξ θ)) ^ 2) =
              128 * (X : ℝ)⁻¹ * ((torusNorm1 P ((diff : ZMod P) * torusDot ξ θ)) ^ 2)⁻¹ := by
            rw [div_eq_mul_inv, mul_inv]; ring
          have hrhs : 128 * ((D ^ (3000 * d) : ℕ) : ℝ) / (X : ℝ) =
              128 * (X : ℝ)⁻¹ * ((D ^ (3000 * d) : ℕ) : ℝ) := by ring
          rw [hlhs, hrhs]
          exact mul_le_mul_of_nonneg_left hinv (by positivity)
        exact hd.trans h2
      have hre_ge : -1 ≤ (eP P (torusDot ξ ((a' : ZMod P) • θ - center))).re := by
        rw [eP_re_balRep]; exact Real.neg_one_le_cos _
      have hprod_le : χ_hat ξ * w_hat ((diff : ZMod P) * torusDot ξ θ) ≤
          384 * ((D ^ (3000 * d) : ℕ) : ℝ) / (X : ℝ) := by
        have h1 := mul_le_mul (hχh_le3 ξ) hwh_le (hwh_nn _) (by norm_num)
        exact h1.trans_eq (by ring)
      have hprod_nn : 0 ≤ χ_hat ξ * w_hat ((diff : ZMod P) * torusDot ξ θ) :=
        mul_nonneg (hχh_nn ξ) (hwh_nn _)
      nlinarith
    -- Combine `ξ = 0` with `box_k.erase 0`!
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have herase_lb : -((box_k.card : ℝ) * (384 * ((D ^ (3000 * d) : ℕ) : ℝ) / (X : ℝ))) ≤
        ∑ ξ ∈ box_k.erase 0, χ_hat ξ * w_hat ((diff : ZMod P) * torusDot ξ θ) *
          (eP P (torusDot ξ ((a' : ZMod P) • θ - center))).re := by
      have hterm_all : ∀ ξ ∈ box_k.erase 0,
          -(384 * ((D ^ (3000 * d) : ℕ) : ℝ) / (X : ℝ)) ≤
            χ_hat ξ * w_hat ((diff : ZMod P) * torusDot ξ θ) *
              (eP P (torusDot ξ ((a' : ZMod P) • θ - center))).re := by
        intro ξ hξ
        have hξ' := (Finset.mem_erase.mp hξ).2
        by_cases hΛξ : Λ ξ
        · exact le_trans (by positivity |> fun h => neg_nonpos.mpr h) (hterm_res ξ hξ' hΛξ)
        · exact hterm_nonres ξ hξ' hΛξ
      have h1 := Finset.sum_le_sum hterm_all
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard_le : ((box_k.erase 0).card : ℝ) ≤ (box_k.card : ℝ) := by
        exact_mod_cast Finset.card_erase_le
      have hnn : 0 ≤ 384 * ((D ^ (3000 * d) : ℕ) : ℝ) / (X : ℝ) := by positivity
      nlinarith
    have hbox_card : (box_k.card : ℝ) ≤ (D : ℝ) ^ (1300 * d) := by
      have hcard : box_k.card = (2 * k + 1) ^ D := by
        dsimp [box_k]; rw [Fintype.card_piFinset_const, Int.card_Icc]
        have heq : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
        rw [heq]
      have hbase : ((2 * k + 1 : ℕ) : ℝ) ≤ (D : ℝ) ^ 13 := by
        have h1 : 2 * D ^ 12 + 1 ≤ D * D ^ 12 := by
          have : 3 ≤ D := by omega
          have : 1 ≤ D ^ 12 := pow_pos hD_pos 12
          nlinarith
        have h2 : D * D ^ 12 = D ^ 13 := by ring
        exact_mod_cast (h2 ▸ h1)
      calc (box_k.card : ℝ) = ((2 * k + 1 : ℕ) : ℝ) ^ D := by rw [hcard, Nat.cast_pow]
        _ ≤ ((D : ℝ) ^ 13) ^ D := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase D
        _ = (D : ℝ) ^ (1300 * d) := by rw [← pow_mul]; congr 1; dsimp [D]; ring
    have herr_lt : (box_k.card : ℝ) * (384 * ((D ^ (3000 * d) : ℕ) : ℝ) / (X : ℝ)) < (X : ℝ) := by
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (box_k.card : ℝ) * (384 * ((D ^ (3000 * d) : ℕ) : ℝ) / (X : ℝ)) ≤
          (D : ℝ) ^ (1300 * d) * (384 * ((D ^ (3000 * d) : ℕ) : ℝ) / (X : ℝ)) :=
        mul_le_mul_of_nonneg_right hbox_card (by positivity)
      have h2 : (D : ℝ) ^ (1300 * d) * (384 * ((D ^ (3000 * d) : ℕ) : ℝ) / (X : ℝ)) < (X : ℝ) := by
        rw [← mul_div_assoc, div_lt_iff₀ hX_pos]
        have hXsq : (X : ℝ) * (X : ℝ) = (D : ℝ) ^ (4400 * d) := by
          dsimp [X]; push_cast; rw [← pow_add]; congr 1; ring
        rw [hXsq]
        have h384 : (384 : ℝ) < (D : ℝ) := by exact_mod_cast (show 384 < D by omega)
        calc (D : ℝ) ^ (1300 * d) * (384 * ((D ^ (3000 * d) : ℕ) : ℝ))
            = 384 * (D : ℝ) ^ (4300 * d) := by push_cast; rw [mul_left_comm, ← pow_add]; congr 1; ring
          _ < (D : ℝ) * (D : ℝ) ^ (4300 * d) := mul_lt_mul_of_pos_right h384 (by positivity)
          _ = (D : ℝ) ^ (4300 * d + 1) := by rw [pow_succ']
          _ ≤ (D : ℝ) ^ (4400 * d) := pow_le_pow_right₀ (by exact_mod_cast hD_pos) (by omega)
      linarith
    linarith
  -- Step 5: Extract `n ∈ I_X` with `χ((a' + n * diff) • θ - center) > 0`, giving `t = (X / 2 + n).toNat < X`!
  have hex_n : ∃ n ∈ I_X, 0 < χ ((((a' : ℤ) + n * (diff : ℤ) : ℤ) : ZMod P) • θ - center) := by
    by_contra hall; push Not at hall
    have hle : ∑ n ∈ I_X, w n * χ ((((a' : ℤ) + n * (diff : ℤ) : ℤ) : ZMod P) • θ - center) ≤ 0 :=
      Finset.sum_nonpos fun n hn => mul_nonpos_of_nonneg_of_nonpos (hw_nn n) (hall n hn)
    linarith
  obtain ⟨n, hn_mem, hχ_pos⟩ := hex_n
  rw [Finset.mem_Icc] at hn_mem
  let tVal : ℕ := ((X / 2 : ℤ) + n).toNat
  have ht_lt : tVal < X := by
    have hnn : 0 ≤ (X / 2 : ℤ) + n := by omega
    have hlt : (X / 2 : ℤ) + n < (X : ℤ) := by omega
    dsimp [tVal]; omega
  have ht_eq : ((a + tVal * diff : ℕ) : ℤ) = (a' : ℤ) + n * (diff : ℤ) := by
    have htZ : (tVal : ℤ) = (X / 2 : ℤ) + n := Int.toNat_of_nonneg (by omega)
    dsimp [a']; rw [htZ]; ring
  let err : Fin D → ZMod P := (((a + tVal * diff : ℕ) : ZMod P) • θ) - center
  have herr_inf : torusInfNorm P err < (1 : ℝ) / ((100 * s * D ^ 4 : ℕ) : ℝ) := by
    by_contra hge; push Not at hge
    have hle := hχ_out err hge
    have heq : ((((a' : ℤ) + n * (diff : ℤ) : ℤ) : ZMod P) • θ - center) = err := by
      dsimp [err]; rw [← ht_eq]; push_cast; rfl
    rw [heq] at hχ_pos; linarith
  have herr_sq : torusEuclidSq P err < ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 := by
    dsimp [torusEuclidSq]
    have hcoord : ∀ r : Fin D, (torusNorm1 P (err r)) ^ 2 < ((1 : ℝ) / ((100 * s * D ^ 4 : ℕ) : ℝ)) ^ 2 := by
      intro r
      have hr := (torusInfNorm_lt_iff hD_pos err).mp herr_inf r
      exact pow_lt_pow_left₀ hr (torusNorm1_nonneg _ _) (by norm_num)
    have hsum_lt : ∑ r : Fin D, (torusNorm1 P (err r)) ^ 2 <
        ∑ _r : Fin D, ((1 : ℝ) / ((100 * s * D ^ 4 : ℕ) : ℝ)) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hD_pos⟩⟩) fun r _ => hcoord r
    have hrhs : ∑ _r : Fin D, ((1 : ℝ) / ((100 * s * D ^ 4 : ℕ) : ℝ)) ^ 2 =
        ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hD_eq : (D : ℝ) = 100 * (s : ℝ) ^ 2 := by dsimp [D, d]; push_cast; ring
      push_cast; rw [hD_eq]; field_simp; ring
    linarith
  -- Step 6: Compute `torusEuclidSq P ((a + tVal * diff) • θ - x y j) = torusEuclidSq P (v₀ + (u + err))`!
  have hvec : (((a + tVal * diff : ℕ) : ZMod P) • θ) - x y j = v₀ + (u + err) := by
    dsimp [err, center]; abel
  let wVec : Fin D → ZMod P := u + err
  have hw_sq : torusEuclidSq P wVec < (ρ / 5) ^ 2 := by
    have hcoord : ∀ r : Fin D, (torusNorm1 P (wVec r)) ^ 2 ≤
        2 * (torusNorm1 P (u r)) ^ 2 + 2 * (torusNorm1 P (err r)) ^ 2 := by
      intro r
      have htri : torusNorm1 P (wVec r) ≤ torusNorm1 P (u r) + torusNorm1 P (err r) :=
        torusNorm1_add_le (P := P) (u r) (err r)
      have hnn : 0 ≤ torusNorm1 P (wVec r) := torusNorm1_nonneg _ _
      nlinarith [sq_nonneg (torusNorm1 P (u r) - torusNorm1 P (err r))]
    calc torusEuclidSq P wVec
        ≤ ∑ r : Fin D, (2 * (torusNorm1 P (u r)) ^ 2 + 2 * (torusNorm1 P (err r)) ^ 2) :=
          Finset.sum_le_sum fun r _ => hcoord r
      _ = 2 * torusEuclidSq P u + 2 * torusEuclidSq P err := by
          dsimp [torusEuclidSq]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ < 2 * ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 + 2 * ((1 : ℝ) / ((10 * D ^ 4 : ℕ) : ℝ)) ^ 2 := by linarith
      _ = (ρ / 5) ^ 2 := by dsimp [ρ]; push_cast; ring
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hw0_lt : torusNorm1 P (wVec ⟨0, hD_pos⟩) < ρ / 5 := by
    have h1 : (torusNorm1 P (wVec ⟨0, hD_pos⟩)) ^ 2 ≤ torusEuclidSq P wVec :=
      Finset.single_le_sum (f := fun r => (torusNorm1 P (wVec r)) ^ 2) (fun r _ => sq_nonneg _) (Finset.mem_univ _)
    nlinarith [torusNorm1_nonneg P (wVec ⟨0, hD_pos⟩)]
  refine ⟨j, ⟨tVal, ht_lt⟩, ?_, ?_⟩
  · rw [hvec]
    have h0_ge : ρ / 2 ≤ torusNorm1 P ((v₀ + wVec) ⟨0, hD_pos⟩) := by
      have htri : torusNorm1 P (v₀ ⟨0, hD_pos⟩) ≤
          torusNorm1 P ((v₀ + wVec) ⟨0, hD_pos⟩) + torusNorm1 P (wVec ⟨0, hD_pos⟩) := by
        have h := torusNorm1_add_le (P := P) ((v₀ + wVec) ⟨0, hD_pos⟩) (((-1 : ℤ) : ZMod P) * wVec ⟨0, hD_pos⟩)
        have hmul := torusNorm1_int_mul_le (P := P) (-1) (wVec ⟨0, hD_pos⟩)
        have h1eq : (|(-1 : ℤ)| : ℝ) = 1 := by norm_num
        rw [h1eq, one_mul] at hmul
        have hcancel : (v₀ + wVec) ⟨0, hD_pos⟩ + ((-1 : ℤ) : ZMod P) * wVec ⟨0, hD_pos⟩ = v₀ ⟨0, hD_pos⟩ := by
          simp only [Pi.add_apply, Int.cast_neg, Int.cast_one]
          ring
        rw [hcancel] at h
        linarith
      linarith [hv₀_0.1]
    calc (ρ / 2) ^ 2 ≤ (torusNorm1 P ((v₀ + wVec) ⟨0, hD_pos⟩)) ^ 2 := pow_le_pow_left₀ (by linarith) h0_ge 2
      _ ≤ torusEuclidSq P (v₀ + wVec) :=
          Finset.single_le_sum (f := fun r => (torusNorm1 P ((v₀ + wVec) r)) ^ 2)
            (fun r _ => sq_nonneg _) (Finset.mem_univ _)
  · rw [hvec]
    have h0_le : torusNorm1 P ((v₀ + wVec) ⟨0, hD_pos⟩) ≤ (19 / 20 : ℝ) * ρ := by
      have htri : torusNorm1 P ((v₀ + wVec) ⟨0, hD_pos⟩) ≤
          torusNorm1 P (v₀ ⟨0, hD_pos⟩) + torusNorm1 P (wVec ⟨0, hD_pos⟩) :=
        torusNorm1_add_le (P := P) (v₀ ⟨0, hD_pos⟩) (wVec ⟨0, hD_pos⟩)
      linarith [hv₀_0.2, hw0_lt]
    have hsplit : torusEuclidSq P (v₀ + wVec) =
        (torusNorm1 P ((v₀ + wVec) ⟨0, hD_pos⟩)) ^ 2 +
          ∑ r ∈ Finset.univ.erase ⟨0, hD_pos⟩, (torusNorm1 P (wVec r)) ^ 2 := by
      dsimp [torusEuclidSq]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hD_pos⟩)]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr0 : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
      simp [v₀, hr0]
    have htail : ∑ r ∈ Finset.univ.erase ⟨0, hD_pos⟩, (torusNorm1 P (wVec r)) ^ 2 ≤ torusEuclidSq P wVec :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => sq_nonneg _
    have h0_sq : (torusNorm1 P ((v₀ + wVec) ⟨0, hD_pos⟩)) ^ 2 ≤ ((19 / 20 : ℝ) * ρ) ^ 2 :=
      pow_le_pow_left₀ (torusNorm1_nonneg _ _) h0_le 2
    rw [hsplit]; nlinarith

open Classical in
/-- **Single-scale off-diagonal van der Waerden coloring (`hunter_vdw_for_scale`, Hunter `arXiv:2111.01099`)**:
For every integer `s ≥ 200`, setting `d = s^2`, `D = 100 * d`, `N = D^{50 d^2}`, `X = D^{2200 d}`:
there exists a `2`-coloring `c : ℕ → Bool` such that:
1. `[0, N)` contains NO `false` `3`-term arithmetic progression, and
2. Every `X`-term arithmetic progression `{a + t * diff : t < X}` inside `[0, N)` (`diff ≥ 1`)
   contains at least one `false` element (so `[0, N)` contains NO `true` `X`-AP!). -/
private lemma hunter_vdw_for_scale (s : ℕ) (hs : 200 ≤ s) :
    let d : ℕ := s ^ 2
    let D : ℕ := 100 * d
    let N : ℕ := D ^ (50 * d ^ 2)
    let X : ℕ := D ^ (2200 * d)
    ∃ c : ℕ → Bool,
      (∀ a diff : ℕ, 1 ≤ diff → a + 2 * diff < N →
        ¬ (c a = false ∧ c (a + diff) = false ∧ c (a + 2 * diff) = false)) ∧
      (∀ a diff : ℕ, 1 ≤ diff → a + (X - 1) * diff < N →
        ∃ t : ℕ, t < X ∧ c (a + t * diff) = false) := by
  intro d D N X
  have hd_ge : 40000 ≤ d := by dsimp [d]; nlinarith
  have hD_ge : 4000000 ≤ D := by dsimp [D]; omega
  have hD_pos : 0 < D := by omega
  -- Pick a prime `P` exceeding all thresholds via `Nat.exists_infinite_primes`!
  let P_min : ℕ :=
    max (max ((d + 1).factorial * (D ^ 16) ^ (d + 1)) (4 * D ^ (28 * d)))
        (max (10 * D ^ (1500 * d)) (2 * N + 2 * X + 100)) + 1
  obtain ⟨P, hP_ge, hP_prime⟩ := Nat.exists_infinite_primes P_min
  have : Fact (Nat.Prime P) := ⟨hP_prime⟩
  have hP_odd : P % 2 = 1 := by
    have hP2 : 2 < P := lt_of_lt_of_le (by dsimp [P_min]; omega) hP_ge
    rcases hP_prime.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hP_fib1 : d.factorial * (D ^ 16) ^ d < P := by
    have h1 : d.factorial ≤ (d + 1).factorial := Nat.factorial_le (Nat.le_succ d)
    have h2 : (D ^ 16) ^ d ≤ (D ^ 16) ^ (d + 1) := Nat.pow_le_pow_right (pow_pos hD_pos 16) (Nat.le_succ d)
    have h3 : d.factorial * (D ^ 16) ^ d ≤ (d + 1).factorial * (D ^ 16) ^ (d + 1) := Nat.mul_le_mul h1 h2
    have h4 : (d + 1).factorial * (D ^ 16) ^ (d + 1) < P_min := by
      dsimp [P_min]; omega
    exact lt_of_le_of_lt h3 (lt_of_lt_of_le h4 hP_ge)
  have hP_fib2 : (d + 1).factorial * (D ^ 12) ^ (d + 1) < P := by
    have h1 : (D ^ 12) ^ (d + 1) ≤ (D ^ 16) ^ (d + 1) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_right hD_pos (by omega)) (d + 1)
    have h2 : (d + 1).factorial * (D ^ 12) ^ (d + 1) ≤ (d + 1).factorial * (D ^ 16) ^ (d + 1) :=
      Nat.mul_le_mul_left _ h1
    have h4 : (d + 1).factorial * (D ^ 16) ^ (d + 1) < P_min := by
      dsimp [P_min]; omega
    exact lt_of_le_of_lt h2 (lt_of_lt_of_le h4 hP_ge)
  have hP_step : 4 * D ^ (28 * d) < P := by
    have : 4 * D ^ (28 * d) < P_min := by dsimp [P_min]; omega
    exact lt_of_lt_of_le this hP_ge
  have hP_tau : 10 * D ^ (1500 * d) < P := by
    have : 10 * D ^ (1500 * d) < P_min := by dsimp [P_min]; omega
    exact lt_of_lt_of_le this hP_ge
  have hP_N : N < P := by
    have : N < P_min := by dsimp [P_min]; omega
    exact lt_of_lt_of_le this hP_ge
  -- Obtain centers `x` (Proposition 2.1) and rotation `θ` (Section 4)!
  obtain ⟨x, hx1, hx2⟩ := exists_well_distributed_centers (s := s) (P := P) hs hP_fib1 hP_step
  obtain ⟨θ, hθ_A, hθ_B⟩ := exists_good_theta (s := s) (P := P) hs hP_fib2 hP_tau hP_N
  -- Choose random shell indices `e : Fin Y → Fin S_size → Fin K_rad` by finite counting!
  let Y : ℕ := D ^ (4 * d)
  let S_size : ℕ := D ^ (100 * d)
  let K_rad : ℕ := D ^ (2 * d - 4)
  let ρ : ℝ := 1 / ((D ^ 4 : ℕ) : ℝ)
  let δ_A : ℝ := 1 / (2 * ((D ^ (2 * d) : ℕ) : ℝ))
  let ESpace := Fin Y → Fin S_size → Fin K_rad
  let IsBlue (e : ESpace) (n : ℕ) : Prop :=
    ∃ (y : Fin Y) (j : Fin S_size),
      let r : ℝ := ρ / 2 + (((e y j).val + 1 : ℕ) : ℝ) * δ_A
      (r - δ_A) ^ 2 ≤ torusEuclidSq P ((n : ZMod P) • θ - x y j) ∧
      torusEuclidSq P ((n : ZMod P) • θ - x y j) < r ^ 2
  -- For EVERY valid AP `(a, diff)` (`a < N`, `1 ≤ diff < N`), the number of bad `e ∈ ESpace`
  -- (where NONE of `a + t * diff`, `t < X`, is blue) is at most `exp(- D^{2 d + 4}) * |ESpace|`!
  have hbad_AP : ∀ a diff : ℕ, 1 ≤ diff → diff < N →
      (((Finset.univ : Finset ESpace).filter fun e => ∀ t : Fin X, ¬ IsBlue e (a + t.val * diff)).card : ℝ) ≤
        Real.exp (-((D : ℝ) ^ (2 * d + 4))) * (Fintype.card ESpace : ℝ) := by
    intro a diff hdiff1 hdiffN
    -- For each `y : Fin Y`, Section 5 gives `(j_y, t_y)` with `(a + t_y * diff) • θ - x y j_y`
    -- inside the shell annulus `[ρ/2, ρ)`!
    have hhit : ∀ y : Fin Y, ∃ (j : Fin S_size) (t : Fin X),
        (ρ / 2) ^ 2 ≤ torusEuclidSq P (((a + t.val * diff : ℕ) : ZMod P) • θ - x y j) ∧
        torusEuclidSq P (((a + t.val * diff : ℕ) : ZMod P) • θ - x y j) < ρ ^ 2 :=
      fun y => red_AP_hits_Y_shells hs hP_odd hP_tau x θ hx2 hθ_B hdiff1 hdiffN y
    let jOf (y : Fin Y) : Fin S_size := Classical.choose (hhit y)
    let tOf (y : Fin Y) : Fin X := Classical.choose (Classical.choose_spec (hhit y))
    have hspec : ∀ y : Fin Y,
        (ρ / 2) ^ 2 ≤ torusEuclidSq P (((a + (tOf y).val * diff : ℕ) : ZMod P) • θ - x y (jOf y)) ∧
        torusEuclidSq P (((a + (tOf y).val * diff : ℕ) : ZMod P) • θ - x y (jOf y)) < ρ ^ 2 :=
      fun y => Classical.choose_spec (Classical.choose_spec (hhit y))
    -- Because the `K_rad` half-open shells partition `[ρ/2, ρ)`, for each `y` there exists a shell index `e_y : Fin K_rad`
    -- such that setting `e y (jOf y) = e_y` forces `IsBlue e (a + (tOf y).val * diff)`!
    have hex_ey : ∀ y : Fin Y, ∃ ey : Fin K_rad,
        let r : ℝ := ρ / 2 + ((ey.val + 1 : ℕ) : ℝ) * δ_A
        (r - δ_A) ^ 2 ≤ torusEuclidSq P (((a + (tOf y).val * diff : ℕ) : ZMod P) • θ - x y (jOf y)) ∧
        torusEuclidSq P (((a + (tOf y).val * diff : ℕ) : ZMod P) • θ - x y (jOf y)) < r ^ 2 := by
      intro y
      let val : ℝ := torusEuclidSq P (((a + (tOf y).val * diff : ℕ) : ZMod P) • θ - x y (jOf y))
      have hlo : (ρ / 2) ^ 2 ≤ val := (hspec y).1
      have hhi : val < ρ ^ 2 := (hspec y).2
      have hKδ : (K_rad : ℝ) * δ_A = ρ / 2 := by
        dsimp [K_rad, δ_A, ρ]
        have hpow : D ^ (2 * d) = D ^ (2 * d - 4) * D ^ 4 := by rw [← pow_add]; congr 1; omega
        have hpowR : ((D ^ (2 * d) : ℕ) : ℝ) = ((D ^ (2 * d - 4) : ℕ) : ℝ) * ((D ^ 4 : ℕ) : ℝ) := by
          exact_mod_cast hpow
        rw [hpowR]; field_simp
      have hδ_pos : 0 < δ_A := by dsimp [δ_A]; positivity
      have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
      -- Pick the largest `k < K_rad` with `(ρ/2 + k * δ_A)^2 ≤ val`!
      let P_k (k : ℕ) : Prop := (ρ / 2 + (k : ℝ) * δ_A) ^ 2 ≤ val
      have hP0 : P_k 0 := by dsimp [P_k]; simpa using hlo
      let k₀ : ℕ := Nat.findGreatest P_k (K_rad - 1)
      have hk₀_le : k₀ ≤ K_rad - 1 := Nat.findGreatest_le (K_rad - 1)
      have hK_pos : 1 ≤ K_rad := pow_pos hD_pos _
      have hk₀_lt : k₀ < K_rad := by omega
      have hk₀_lo : P_k k₀ := Nat.findGreatest_spec (Nat.zero_le _) hP0
      have hk₀_hi : val < (ρ / 2 + ((k₀ + 1 : ℕ) : ℝ) * δ_A) ^ 2 := by
        by_cases htop : k₀ = K_rad - 1
        · have heq : ((k₀ + 1 : ℕ) : ℝ) = (K_rad : ℝ) := by exact_mod_cast (show k₀ + 1 = K_rad by omega)
          rw [heq, hKδ, show ρ / 2 + ρ / 2 = ρ by ring]; exact hhi
        · by_contra hle; push Not at hle
          exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k₀) (by omega) hle
      refine ⟨⟨k₀, hk₀_lt⟩, ?_, hk₀_hi⟩
      have heq : ρ / 2 + ((k₀ + 1 : ℕ) : ℝ) * δ_A - δ_A = ρ / 2 + (k₀ : ℝ) * δ_A := by push_cast; ring
      rw [heq]; exact hk₀_lo
    let eHit (y : Fin Y) : Fin K_rad := Classical.choose (hex_ey y)
    -- Every bad `e` must avoid `eHit y` at `(y, jOf y)` for ALL `y : Fin Y`!
    have hsub_miss : (Finset.univ : Finset ESpace).filter (fun e => ∀ t : Fin X, ¬ IsBlue e (a + t.val * diff)) ⊆
        (Finset.univ : Finset ESpace).filter (fun e => ∀ y : Fin Y, e y (jOf y) ≠ eHit y) := by
      intro e he
      rw [Finset.mem_filter] at he ⊢
      refine ⟨Finset.mem_univ _, fun y heq => ?_⟩
      apply he.2 (tOf y)
      refine ⟨y, jOf y, ?_⟩
      rw [heq]
      exact Classical.choose_spec (hex_ey y)
    -- Exact cardinality of `{e : ESpace | ∀ y, e y (jOf y) ≠ eHit y}` is `(K_rad - 1)^Y * K_rad^{Y * (S_size - 1)}`!
    have hcard_miss : ((Finset.univ : Finset ESpace).filter (fun e => ∀ y : Fin Y, e y (jOf y) ≠ eHit y)).card =
        (K_rad - 1) ^ Y * K_rad ^ (Y * (S_size - 1)) := by
      let GoodE (y : Fin Y) : Finset (Fin S_size → Fin K_rad) :=
        (Finset.univ : Finset (Fin S_size → Fin K_rad)).filter fun f => f (jOf y) ≠ eHit y
      have heq_pi : (Finset.univ : Finset ESpace).filter (fun e => ∀ y : Fin Y, e y (jOf y) ≠ eHit y) =
          Fintype.piFinset GoodE := by
        ext e
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        simp only [Finset.mem_univ, true_and, GoodE, Finset.mem_filter]
      have hcard_GoodE : ∀ y : Fin Y, (GoodE y).card = (K_rad - 1) * K_rad ^ (S_size - 1) := by
        intro y
        let A1 : Finset (Fin K_rad) := (Finset.univ : Finset (Fin K_rad)).erase (eHit y)
        let Rest := {j : Fin S_size // j ≠ jOf y}
        have hbij : (GoodE y).card = (A1 ×ˢ (Finset.univ : Finset (Rest → Fin K_rad))).card := by
          refine Finset.card_bij (fun f _ => (f (jOf y), fun j => f j.val)) ?_ ?_ ?_
          · intro f hf
            exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hf).2, Finset.mem_univ _⟩,
              Finset.mem_univ _⟩
          · intro f₁ _ f₂ _ heq
            have h1 : f₁ (jOf y) = f₂ (jOf y) := congrArg Prod.fst heq
            have h2 : (fun j : Rest => f₁ j.val) = (fun j : Rest => f₂ j.val) := congrArg Prod.snd heq
            funext j
            by_cases hj : j = jOf y
            · subst hj; exact h1
            · exact congrFun h2 ⟨j, hj⟩
          · intro ⟨k₁, g⟩ hkg
            rw [Finset.mem_product, Finset.mem_erase] at hkg
            let f : Fin S_size → Fin K_rad := fun j => if h : j = jOf y then k₁ else g ⟨j, h⟩
            refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, hkg.1.1]⟩, ?_⟩
            ext
            · simp [f]
            · rename_i j; simp [f, j.property]
        rw [hbij, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      rw [heq_pi, Fintype.card_piFinset]
      calc ∏ y : Fin Y, (GoodE y).card
          = ∏ _y : Fin Y, ((K_rad - 1) * K_rad ^ (S_size - 1)) := Finset.prod_congr rfl fun y _ => hcard_GoodE y
        _ = ((K_rad - 1) * K_rad ^ (S_size - 1)) ^ Y := by simp
        _ = (K_rad - 1) ^ Y * K_rad ^ (Y * (S_size - 1)) := by rw [mul_pow, ← pow_mul, mul_comm (S_size - 1) Y]
    have hE_card : (Fintype.card ESpace : ℝ) = (K_rad : ℝ) ^ Y * (K_rad : ℝ) ^ (Y * (S_size - 1)) := by
      have hS_pos : 1 ≤ S_size := pow_pos hD_pos _
      have heq : Fintype.card ESpace = K_rad ^ (Y * S_size) := by
        dsimp [ESpace]; rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
          ← pow_mul, mul_comm S_size Y]
      have hmul : Y * S_size = Y + Y * (S_size - 1) := by
        have : Y + Y * (S_size - 1) = Y * S_size := by rw [← mul_one_add, Nat.add_sub_of_le hS_pos]
        exact this.symm
      rw [heq, hmul, pow_add]
      push_cast; rfl
    have hK_pos : 1 ≤ K_rad := pow_pos hD_pos _
    have hsub_pow : ((K_rad - 1 : ℕ) : ℝ) ^ Y ≤ (K_rad : ℝ) ^ Y * Real.exp (-((D : ℝ) ^ (2 * d + 4))) := by
      rw [Nat.cast_sub hK_pos, Nat.cast_one]
      refine (sub_pow_le_mul_exp (by positivity) (by norm_num) (by exact_mod_cast hK_pos) Y).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have heq : (1 : ℝ) * (Y : ℝ) / (K_rad : ℝ) = (D : ℝ) ^ (2 * d + 4) := by
        dsimp [Y, K_rad]
        have hpow : D ^ (4 * d) = D ^ (2 * d - 4) * D ^ (2 * d + 4) := by rw [← pow_add]; congr 1; omega
        have hpowR : ((D ^ (4 * d) : ℕ) : ℝ) = ((D ^ (2 * d - 4) : ℕ) : ℝ) * ((D ^ (2 * d + 4) : ℕ) : ℝ) := by
          exact_mod_cast hpow
        push_cast at hpowR ⊢; rw [one_mul, hpowR, mul_div_cancel_left₀ _ (by positivity)]
      rw [heq]
    have hle1 : (((Finset.univ : Finset ESpace).filter fun e => ∀ t : Fin X, ¬ IsBlue e (a + t.val * diff)).card : ℝ) ≤
        ((K_rad - 1 : ℕ) : ℝ) ^ Y * (K_rad : ℝ) ^ (Y * (S_size - 1)) := by
      have := Finset.card_le_card hsub_miss
      rw [hcard_miss] at this
      exact_mod_cast this
    calc (((Finset.univ : Finset ESpace).filter fun e => ∀ t : Fin X, ¬ IsBlue e (a + t.val * diff)).card : ℝ)
        ≤ ((K_rad - 1 : ℕ) : ℝ) ^ Y * (K_rad : ℝ) ^ (Y * (S_size - 1)) := hle1
      _ ≤ ((K_rad : ℝ) ^ Y * Real.exp (-((D : ℝ) ^ (2 * d + 4)))) * (K_rad : ℝ) ^ (Y * (S_size - 1)) :=
          mul_le_mul_of_nonneg_right hsub_pow (by positivity)
      _ = Real.exp (-((D : ℝ) ^ (2 * d + 4))) * (Fintype.card ESpace : ℝ) := by rw [hE_card]; ring
  -- Union bound over all `N^2` pairs `(a, diff) ∈ Fin N × Ico 1 N`!
  let Pairs : Finset (ℕ × ℕ) := (Finset.range N) ×ˢ (Finset.Ico 1 N)
  let BadE : Finset ESpace := (Finset.univ : Finset ESpace).filter fun e =>
    ∃ p ∈ Pairs, ∀ t : Fin X, ¬ IsBlue e (p.1 + t.val * p.2)
  have hBadE_lt : (BadE.card : ℝ) < (Fintype.card ESpace : ℝ) := by
    have hsub : BadE ⊆ Pairs.biUnion fun p =>
        (Finset.univ : Finset ESpace).filter fun e => ∀ t : Fin X, ¬ IsBlue e (p.1 + t.val * p.2) := by
      intro e he
      obtain ⟨p, hp, hall⟩ := (Finset.mem_filter.mp he).2
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩
    have hsum : (BadE.card : ℝ) ≤ (Pairs.card : ℝ) * (Real.exp (-((D : ℝ) ^ (2 * d + 4))) * (Fintype.card ESpace : ℝ)) := by
      have h1 : (BadE.card : ℝ) ≤ ∑ p ∈ Pairs,
          (((Finset.univ : Finset ESpace).filter fun e => ∀ t : Fin X, ¬ IsBlue e (p.1 + t.val * p.2)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h2 : (BadE.card : ℝ) ≤ ∑ _p ∈ Pairs, (Real.exp (-((D : ℝ) ^ (2 * d + 4))) * (Fintype.card ESpace : ℝ)) :=
        h1.trans (Finset.sum_le_sum fun p hp => by
          rw [Finset.mem_product, Finset.mem_Ico] at hp
          exact hbad_AP p.1 p.2 hp.2.1 hp.2.2)
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      exact h2
    have hPairs_le : (Pairs.card : ℝ) ≤ (D : ℝ) ^ (100 * d ^ 2) := by
      have h1 : Pairs.card ≤ N * N := by
        dsimp [Pairs]; rw [Finset.card_product, Finset.card_range, Nat.card_Ico]
        exact Nat.mul_le_mul_left N (Nat.sub_le N 1)
      have h2 : N * N = D ^ (100 * d ^ 2) := by
        dsimp [N]; rw [← pow_add]; congr 1; ring
      exact_mod_cast (h2 ▸ h1)
    have hexp_gt : (D : ℝ) ^ (100 * d ^ 2) < Real.exp ((D : ℝ) ^ (2 * d + 4)) := by
      refine D_pow_lt_exp (by omega) ?_
      have h1 : (100 * d ^ 2) * (20 * s) < D ^ 3 := by
        have h5 : 2000 * s ^ 5 < 1000000 * s ^ 6 := by nlinarith [pow_pos (by omega : 0 < s) 5]
        have hlhs : (100 * d ^ 2) * (20 * s) = 2000 * s ^ 5 := by dsimp [d]; ring
        have hrhs : D ^ 3 = 1000000 * s ^ 6 := by dsimp [D, d]; ring
        omega
      have h2 : D ^ 3 ≤ D ^ (2 * d + 4) := Nat.pow_le_pow_right hD_pos (by omega)
      exact_mod_cast (lt_of_lt_of_le h1 h2)
    have hpref_lt : (Pairs.card : ℝ) * Real.exp (-((D : ℝ) ^ (2 * d + 4))) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact lt_of_le_of_lt hPairs_le hexp_gt
    have hE_pos : (0 : ℝ) < (Fintype.card ESpace : ℝ) := by
      have : 0 < Fintype.card ESpace := by
        dsimp [ESpace]; rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
        exact pow_pos (pow_pos (pow_pos hD_pos _) _) _
      exact_mod_cast this
    calc (BadE.card : ℝ) ≤ ((Pairs.card : ℝ) * Real.exp (-((D : ℝ) ^ (2 * d + 4)))) * (Fintype.card ESpace : ℝ) := by linarith
      _ < 1 * (Fintype.card ESpace : ℝ) := mul_lt_mul_of_pos_right hpref_lt hE_pos
      _ = (Fintype.card ESpace : ℝ) := one_mul _
  have hcard_lt : BadE.card < (Finset.univ : Finset ESpace).card := by
    rw [Finset.card_univ]; exact_mod_cast hBadE_lt
  obtain ⟨e, _, he_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  -- Define the `2`-coloring `c n := !(decide (IsBlue e n))` (so `c n = false ↔ IsBlue e n`)!
  let c : ℕ → Bool := fun n => if IsBlue e n then false else true
  have hc_false : ∀ n, c n = false ↔ IsBlue e n := fun n => by
    dsimp [c]; split_ifs with h <;> simp [h]
  refine ⟨c, ?_, ?_⟩
  · intro a diff hdiff1 hN ⟨h1, h2, h3⟩
    exact blue_no_3AP hs hP_odd x e θ hx1 hθ_A hdiff1 hN
      ⟨(hc_false _).mp h1, (hc_false _).mp h2, (hc_false _).mp h3⟩
  · intro a diff hdiff1 hN
    have hX1 : 1 ≤ X := pow_pos hD_pos _
    have hX2 : 2 ≤ X := le_trans (by omega : 2 ≤ D) (Nat.le_self_pow (by omega) D)
    have haN : a < N := by omega
    have hdiffN : diff < N := by
      have : diff ≤ (X - 1) * diff := Nat.le_mul_of_pos_left diff (by omega)
      omega
    have hnot_all : ¬ ∀ t : Fin X, ¬ IsBlue e (a + t.val * diff) := fun hall =>
      he_not (Finset.mem_filter.mpr ⟨Finset.mem_univ e, (a, diff),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr haN, Finset.mem_Ico.mpr ⟨hdiff1, hdiffN⟩⟩, hall⟩)
    push Not at hnot_all
    obtain ⟨t, ht⟩ := hnot_all
    exact ⟨t.val, t.isLt, (hc_false _).mpr ht⟩

/-! ### Part 4: Zach Hunter's Alternating Dyadic-Block Coloring & Erdős Problem #984 -/

private def scaleN (s : ℕ) : ℕ := (100 * s ^ 2) ^ (50 * (s ^ 2) ^ 2)
private def scaleX (s : ℕ) : ℕ := (100 * s ^ 2) ^ (2200 * s ^ 2)

private lemma scaleN_step_le_cube {s : ℕ} (hs : 200 ≤ s) :
    scaleN (s + 1) ≤ (scaleN s) ^ 3 := by
  dsimp [scaleN]
  have hbase : 100 * (s + 1) ^ 2 ≤ (100 * s ^ 2) ^ 2 := by
    have h1 : (s + 1) ^ 2 ≤ 2 * s ^ 2 := by nlinarith
    have h2 : 1 ≤ s ^ 2 := by nlinarith
    nlinarith
  have hexp : 100 * ((s + 1) ^ 2) ^ 2 ≤ 150 * (s ^ 2) ^ 2 := by
    have h1 : (s + 1) ^ 2 ≤ s ^ 2 + 2 * s + 1 := by nlinarith
    have h2 : ((s + 1) ^ 2) ^ 2 = s ^ 4 + 4 * s ^ 3 + 6 * s ^ 2 + 4 * s + 1 := by ring
    have h3 : (s ^ 2) ^ 2 = s ^ 4 := by ring
    rw [h2, h3]
    have h4 : 4 * s ^ 3 + 6 * s ^ 2 + 4 * s + 1 ≤ s ^ 4 / 2 := by
      have : 8 * s ^ 3 + 12 * s ^ 2 + 8 * s + 2 ≤ s ^ 4 := by nlinarith [pow_pos (by omega : 0 < s) 2]
      omega
    omega
  calc (100 * (s + 1) ^ 2) ^ (50 * ((s + 1) ^ 2) ^ 2)
      ≤ ((100 * s ^ 2) ^ 2) ^ (50 * ((s + 1) ^ 2) ^ 2) := Nat.pow_le_pow_left hbase _
    _ = (100 * s ^ 2) ^ (100 * ((s + 1) ^ 2) ^ 2) := by rw [← pow_mul]; congr 1; ring
    _ ≤ (100 * s ^ 2) ^ (150 * (s ^ 2) ^ 2) := Nat.pow_le_pow_right (by nlinarith) hexp
    _ = ((100 * s ^ 2) ^ (50 * (s ^ 2) ^ 2)) ^ 3 := by
        conv_rhs => rw [← pow_mul]
        congr 1; ring

private lemma scaleN_strictMono_ge {s : ℕ} (hs : 200 ≤ s) : scaleN s < scaleN (s + 1) := by
  dsimp [scaleN]
  have h1 : 100 * s ^ 2 < 100 * (s + 1) ^ 2 := by nlinarith
  have h2 : 50 * (s ^ 2) ^ 2 ≤ 50 * ((s + 1) ^ 2) ^ 2 := by nlinarith
  have hpos : 0 < 50 * (s ^ 2) ^ 2 := by nlinarith [pow_pos (by omega : 0 < s) 2]
  exact lt_of_lt_of_le (Nat.pow_lt_pow_left h1 (by omega)) (Nat.pow_le_pow_right (by nlinarith) h2)

/-- **Public off-diagonal van der Waerden theorem (Hunter `arXiv:2111.01099`)**:
For every `ε > 0`, there exists `L₀` such that for every `L ≥ L₀`, `[0, L)` can be `2`-colored with
no `false` `3`-term arithmetic progression and no `true` `k`-term arithmetic progression of length
`k > L^ε`. -/
theorem hunter_vdw_coloring :
    ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ c : ℕ → Bool,
        ¬ HasMonoAPIn c false 0 L 3 ∧
        ∀ k : ℕ, HasMonoAPIn c true 0 L k → (k : ℝ) ≤ (L : ℝ) ^ ε := by
  intro ε hε
  let s₀ : ℕ := max 201 (Nat.ceil (132 / ε) + 1)
  have hs₀_201 : 201 ≤ s₀ := le_max_left _ _
  have hs₀_eps : (132 : ℝ) ≤ ε * (s₀ : ℝ) ^ 2 := by
    have h1 : 132 / ε < (s₀ : ℝ) := by
      have : (Nat.ceil (132 / ε) : ℝ) + 1 ≤ (s₀ : ℝ) := by exact_mod_cast le_max_right 201 (Nat.ceil (132 / ε) + 1)
      linarith [Nat.le_ceil (132 / ε)]
    have h2 : (132 : ℝ) < (s₀ : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    have h3 : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast (show 1 ≤ s₀ by omega)
    nlinarith
  refine ⟨scaleN s₀, fun L hL => ?_⟩
  have hex_s : ∃ s : ℕ, 200 ≤ s ∧ L ≤ scaleN s := by
    refine ⟨max 200 L, le_max_left _ _, ?_⟩
    have hs1 : 1 ≤ max 200 L := by omega
    have hLle : L ≤ 100 * (max 200 L) ^ 2 := by
      have : L ≤ max 200 L := le_max_right _ _
      nlinarith
    have hexp_ne : 50 * ((max 200 L) ^ 2) ^ 2 ≠ 0 := by positivity
    exact le_trans hLle (Nat.le_self_pow hexp_ne _)
  classical
  let s : ℕ := Nat.find hex_s
  have hs_spec : 200 ≤ s ∧ L ≤ scaleN s := Nat.find_spec hex_s
  have hs_ge_s₀ : s₀ ≤ s := by
    by_contra hlt; push Not at hlt
    have hmono : ∀ a b : ℕ, 200 ≤ a → a < b → scaleN a < scaleN b := by
      intro a b ha hab
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases h : a = b
        · subst h; exact scaleN_strictMono_ge ha
        · exact lt_trans (ih (by omega)) (scaleN_strictMono_ge (by omega))
    have := hmono s s₀ hs_spec.1 hlt
    omega
  have hL_ge_prev : scaleN (s - 1) < L := by
    by_contra hle; push Not at hle
    have hlt : s - 1 < s := by omega
    exact Nat.find_min hex_s hlt ⟨by omega, hle⟩
  have hNs_le : scaleN s ≤ L ^ 3 := by
    have h1 : scaleN s ≤ (scaleN (s - 1)) ^ 3 := by
      have heq : s - 1 + 1 = s := by omega
      simpa [heq] using scaleN_step_le_cube (s := s - 1) (by omega)
    exact h1.trans (Nat.pow_le_pow_left (le_of_lt hL_ge_prev) 3)
  obtain ⟨c, hno3, hnoX⟩ := hunter_vdw_for_scale s hs_spec.1
  refine ⟨c, ?_, ?_⟩
  · rintro ⟨a, diff, hdiff1, _, hlt, hall⟩
    have hltN : a + 2 * diff < scaleN s := by
      have : (3 - 1) * diff = 2 * diff := by ring
      omega
    exact hno3 a diff hdiff1 hltN ⟨by simpa using hall 0 (by omega), by simpa using hall 1 (by omega), hall 2 (by omega)⟩
  · intro k ⟨a, diff, hdiff1, _, hlt, hall⟩
    have hk_lt_X : k < scaleX s := by
      by_contra hge; push Not at hge
      have hltN : a + (scaleX s - 1) * diff < scaleN s := by
        have : (scaleX s - 1) * diff ≤ (k - 1) * diff := Nat.mul_le_mul_right diff (by omega)
        omega
      obtain ⟨t, ht, hcf⟩ := hnoX a diff hdiff1 hltN
      have hct := hall t (lt_of_lt_of_le ht hge)
      rw [hcf] at hct; exact Bool.noConfusion hct
    have hX_pow : (scaleX s) ^ (s ^ 2) ≤ L ^ 132 := by
      have hid : (scaleX s) ^ (s ^ 2) = (scaleN s) ^ 44 := by
        dsimp [scaleX, scaleN]; rw [← pow_mul, ← pow_mul]; congr 1; ring
      rw [hid]
      calc (scaleN s) ^ 44 ≤ (L ^ 3) ^ 44 := Nat.pow_le_pow_left hNs_le 44
        _ = L ^ 132 := by rw [← pow_mul]
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by
      have h1 : 0 < 100 * s₀ ^ 2 := by nlinarith
      have : 1 ≤ scaleN s₀ := Nat.pow_pos h1
      exact_mod_cast (le_trans this hL)
    have hX_le : (scaleX s : ℝ) ≤ (L : ℝ) ^ ε := by
      have h1 : ((scaleX s : ℝ) ^ (s ^ 2)) ≤ (L : ℝ) ^ (132 : ℕ) := by exact_mod_cast hX_pow
      have h2 : (L : ℝ) ^ (132 : ℕ) ≤ ((L : ℝ) ^ ε) ^ (s ^ 2) := by
        rw [← Real.rpow_natCast (L : ℝ) 132, ← Real.rpow_natCast ((L : ℝ) ^ ε) (s ^ 2),
          ← Real.rpow_mul (by linarith)]
        refine Real.rpow_le_rpow_of_exponent_le hL_ge1 ?_
        have hs_R : (s₀ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge_s₀
        have : (s₀ : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_R 2
        push_cast; nlinarith
      have h3 : (scaleX s : ℝ) ^ (s ^ 2) ≤ ((L : ℝ) ^ ε) ^ (s ^ 2) := h1.trans h2
      have hpow_pos : 0 < s ^ 2 := by nlinarith [hs_spec.1]
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (Real.rpow_nonneg (by linarith) ε) (by omega : s ^ 2 ≠ 0)
      linarith
    exact le_trans (by exact_mod_cast le_of_lt hk_lt_X) hX_le

private lemma exists_scale_for_block (t : ℕ) : ∃ s : ℕ, 200 ≤ s ∧ 99 * 100 ^ t ≤ scaleN s := by
  let L := 99 * 100 ^ t
  refine ⟨max 200 L, le_max_left _ _, ?_⟩
  have h1 : L ≤ 100 * (max 200 L) ^ 2 := by
    have : L ≤ max 200 L := le_max_right _ _
    nlinarith
  have hs1 : 1 ≤ max 200 L := by omega
  have hexp_ne : 50 * ((max 200 L) ^ 2) ^ 2 ≠ 0 := by positivity
  exact le_trans h1 (Nat.le_self_pow hexp_ne _)

private lemma scaleX_block_subpoly {ε : ℝ} (hε : 0 < ε) :
    let sOf (t : ℕ) : ℕ := by classical exact Nat.find (exists_scale_for_block t)
    ∃ T₀ : ℕ, ∀ t : ℕ, T₀ ≤ t → (scaleX (sOf t) : ℝ) ≤ ((100 ^ t : ℕ) : ℝ) ^ ε := by
  classical
  intro sOf
  let s₀ : ℕ := max 201 (Nat.ceil (132 / ε) + 1)
  have hs₀_201 : 201 ≤ s₀ := le_max_left _ _
  refine ⟨scaleN s₀ + 10, fun t ht => ?_⟩
  have hsOf_ge : 200 ≤ sOf t := (Nat.find_spec (exists_scale_for_block t)).1
  have hsOf_N : 99 * 100 ^ t ≤ scaleN (sOf t) := (Nat.find_spec (exists_scale_for_block t)).2
  have hLt_gt : scaleN s₀ < 99 * 100 ^ t := by
    have h1 : t < 100 ^ t := Nat.lt_pow_self (by norm_num : 1 < 100)
    omega
  have hs_ge : s₀ ≤ sOf t := by
    by_contra hlt; push Not at hlt
    have hmono : ∀ a b : ℕ, 200 ≤ a → a < b → scaleN a < scaleN b := by
      intro a b ha hab
      induction b with
      | zero => omega
      | succ b ih =>
        by_cases h : a = b
        · subst h; exact scaleN_strictMono_ge ha
        · exact lt_trans (ih (by omega)) (scaleN_strictMono_ge (by omega))
    have h1 := hmono (sOf t) s₀ hsOf_ge hlt
    omega
  have hprev : scaleN (sOf t - 1) < 99 * 100 ^ t := by
    by_contra hle; push Not at hle
    exact Nat.find_min (exists_scale_for_block t) (show sOf t - 1 < sOf t by omega) ⟨by omega, hle⟩
  have hNs_le : scaleN (sOf t) ≤ (99 * 100 ^ t) ^ 3 := by
    have h1 : scaleN (sOf t) ≤ (scaleN (sOf t - 1)) ^ 3 := by
      have heq : sOf t - 1 + 1 = sOf t := by omega
      simpa [heq] using scaleN_step_le_cube (s := sOf t - 1) (by omega)
    exact h1.trans (Nat.pow_le_pow_left (le_of_lt hprev) 3)
  have h99_cube : (99 * 100 ^ t) ^ 3 ≤ (100 ^ t) ^ 4 := by
    rw [mul_pow, show (100 ^ t) ^ 4 = (100 ^ t) * (100 ^ t) ^ 3 by ring]
    refine Nat.mul_le_mul_right _ ?_
    have h3 : 99 ^ 3 ≤ 100 ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h4 : 100 ^ 3 ≤ 100 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    exact h3.trans h4
  have hX_pow : (scaleX (sOf t)) ^ ((sOf t) ^ 2) ≤ (100 ^ t) ^ 176 := by
    have hid : (scaleX (sOf t)) ^ ((sOf t) ^ 2) = (scaleN (sOf t)) ^ 44 := by
      dsimp [scaleX, scaleN]; rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [hid]
    calc (scaleN (sOf t)) ^ 44 ≤ ((99 * 100 ^ t) ^ 3) ^ 44 := Nat.pow_le_pow_left hNs_le 44
      _ ≤ ((100 ^ t) ^ 4) ^ 44 := Nat.pow_le_pow_left h99_cube 44
      _ = (100 ^ t) ^ 176 := by rw [← pow_mul]
  have h100_ge1 : (1 : ℝ) ≤ ((100 ^ t : ℕ) : ℝ) := by exact_mod_cast (Nat.pow_pos (show 0 < 100 by omega))
  have h1 : ((scaleX (sOf t) : ℝ) ^ ((sOf t) ^ 2)) ≤ ((100 ^ t : ℕ) : ℝ) ^ (176 : ℕ) := by
    exact_mod_cast hX_pow
  have h176_le : (176 : ℝ) ≤ ε * ((sOf t : ℝ) ^ 2) := by
    have h1' : 132 / ε < (s₀ : ℝ) := by
      have : (Nat.ceil (132 / ε) : ℝ) + 1 ≤ (s₀ : ℝ) := by exact_mod_cast le_max_right 201 (Nat.ceil (132 / ε) + 1)
      linarith [Nat.le_ceil (132 / ε)]
    have h2' : (132 : ℝ) < (s₀ : ℝ) * ε := (div_lt_iff₀ hε).mp h1'
    have h3' : (201 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀_201
    have h4' : (s₀ : ℝ) ≤ (sOf t : ℝ) := by exact_mod_cast hs_ge
    nlinarith
  have h2 : ((100 ^ t : ℕ) : ℝ) ^ (176 : ℕ) ≤ (((100 ^ t : ℕ) : ℝ) ^ ε) ^ ((sOf t) ^ 2) := by
    rw [← Real.rpow_natCast ((100 ^ t : ℕ) : ℝ) 176,
      ← Real.rpow_natCast (((100 ^ t : ℕ) : ℝ) ^ ε) ((sOf t) ^ 2),
      ← Real.rpow_mul (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le h100_ge1 ?_
    push_cast; exact h176_le
  have h3 : (scaleX (sOf t) : ℝ) ^ ((sOf t) ^ 2) ≤ (((100 ^ t : ℕ) : ℝ) ^ ε) ^ ((sOf t) ^ 2) := h1.trans h2
  have hpow_ne : (sOf t) ^ 2 ≠ 0 := by nlinarith
  by_contra hgt; push Not at hgt
  have := pow_lt_pow_left₀ hgt (Real.rpow_nonneg (by linarith) ε) hpow_ne
  linarith

/-- **JSP-000817 (Erdős Problem #984, solved affirmatively by Zach Hunter 2025)**:
There exists a `2`-coloring `c : ℕ → Bool` of the positive integers such that for every `ε > 0`,
there exists a constant `C > 0` for which every monochromatic `k`-term arithmetic progression
`{a, a + d, …, a + (k - 1) d}` (`a ≥ 1`, `d ≥ 1`) satisfies `k ≤ C · a^ε`. -/
theorem erdos_984 :
    ∃ c : ℕ → Bool, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (a d k : ℕ), 1 ≤ a → 1 ≤ d → IsMonoAP c a d k →
        (k : ℝ) ≤ C * (a : ℝ) ^ ε := by
  classical
  let sOf (t : ℕ) : ℕ := Nat.find (exists_scale_for_block t)
  have hsOf_ge : ∀ t, 200 ≤ sOf t := fun t => (Nat.find_spec (exists_scale_for_block t)).1
  have hsOf_N : ∀ t, 99 * 100 ^ t ≤ scaleN (sOf t) := fun t => (Nat.find_spec (exists_scale_for_block t)).2
  let cBlock (t : ℕ) : ℕ → Bool := Classical.choose (hunter_vdw_for_scale (sOf t) (hsOf_ge t))
  have hcBlock_no3 : ∀ t a diff, 1 ≤ diff → a + 2 * diff < scaleN (sOf t) →
      ¬ (cBlock t a = false ∧ cBlock t (a + diff) = false ∧ cBlock t (a + 2 * diff) = false) :=
    fun t => (Classical.choose_spec (hunter_vdw_for_scale (sOf t) (hsOf_ge t))).1
  have hcBlock_noX : ∀ t a diff, 1 ≤ diff → a + (scaleX (sOf t) - 1) * diff < scaleN (sOf t) →
      ∃ i : ℕ, i < scaleX (sOf t) ∧ cBlock t (a + i * diff) = false :=
    fun t => (Classical.choose_spec (hunter_vdw_for_scale (sOf t) (hsOf_ge t))).2
  let blk (n : ℕ) : ℕ := Nat.log 100 n
  have hblk_bounds : ∀ n : ℕ, 1 ≤ n → 100 ^ (blk n) ≤ n ∧ n < 100 ^ (blk n + 1) := fun n hn =>
    ⟨Nat.pow_log_le_self 100 (by omega), Nat.lt_pow_succ_log_self (by norm_num : 1 < 100) n⟩
  have hblk_eq : ∀ n t : ℕ, 100 ^ t ≤ n → n < 100 ^ (t + 1) → blk n = t := fun n t hlo hhi => by
    have h1 : t ≤ blk n := Nat.le_log_of_pow_le (by norm_num : 1 < 100) hlo
    have h2 : blk n < t + 1 := Nat.log_lt_of_lt_pow (by have : 0 < 100 ^ t := Nat.pow_pos (by omega); omega) hhi
    omega
  let col : ℕ → Bool := fun n =>
    let t := blk n
    if t % 2 = 0 then cBlock t (n - 100 ^ t) else !(cBlock t (n - 100 ^ t))
  have hno_bad3 : ∀ t a diff : ℕ, 1 ≤ diff → 100 ^ t ≤ a → a + 2 * diff < 100 ^ (t + 1) →
      let b : Bool := if t % 2 = 0 then false else true
      ¬ (col a = b ∧ col (a + diff) = b ∧ col (a + 2 * diff) = b) := by
    intro t a diff hdiff1 hlo hhi b ⟨h0, h1, h2⟩
    have hblk0 : blk a = t := hblk_eq a t hlo (by omega)
    have hblk1 : blk (a + diff) = t := hblk_eq (a + diff) t (by omega) (by omega)
    have hblk2 : blk (a + 2 * diff) = t := hblk_eq (a + 2 * diff) t (by omega) hhi
    have ha_lt : (a - 100 ^ t) + 2 * diff < scaleN (sOf t) := by
      have hpow : 100 ^ (t + 1) = 100 ^ t + 99 * 100 ^ t := by rw [pow_succ]; ring
      have := hsOf_N t; omega
    have hsub1 : a + diff - 100 ^ t = (a - 100 ^ t) + diff := by omega
    have hsub2 : a + 2 * diff - 100 ^ t = (a - 100 ^ t) + 2 * diff := by omega
    apply hcBlock_no3 t (a - 100 ^ t) diff hdiff1 ha_lt
    dsimp [col, b] at h0 h1 h2
    rw [hblk0] at h0; rw [hblk1, hsub1] at h1; rw [hblk2, hsub2] at h2
    split_ifs at h0 h1 h2 with hev
    · exact ⟨h0, h1, h2⟩
    · exact ⟨by cases hc : cBlock t (a - 100 ^ t) <;> simp_all,
             by cases hc : cBlock t (a - 100 ^ t + diff) <;> simp_all,
             by cases hc : cBlock t (a - 100 ^ t + 2 * diff) <;> simp_all⟩
  have hno_long_in_block : ∀ t a diff m : ℕ, 1 ≤ diff → 100 ^ t ≤ a →
      a + (m - 1) * diff < 100 ^ (t + 1) → IsMonoAP col a diff m → m ≤ max 3 (scaleX (sOf t)) := by
    intro t a diff m hdiff1 hlo hhi hmono
    by_contra hgt; push Not at hgt
    have hm3 : 3 < m := lt_of_le_of_lt (le_max_left _ _) hgt
    have hmX : scaleX (sOf t) < m := lt_of_le_of_lt (le_max_right _ _) hgt
    let b_forbid : Bool := if t % 2 = 0 then false else true
    by_cases hcol_eq : col a = b_forbid
    · have h2lt : a + 2 * diff < 100 ^ (t + 1) := by
        have : 2 * diff ≤ (m - 1) * diff := Nat.mul_le_mul_right diff (by omega)
        omega
      refine hno_bad3 t a diff hdiff1 hlo h2lt ⟨hcol_eq, ?_, ?_⟩
      · change col (a + diff) = b_forbid; rw [← hcol_eq]; simpa using hmono 1 (by omega)
      · change col (a + 2 * diff) = b_forbid; rw [← hcol_eq]; simpa using hmono 2 (by omega)
    · have hX_ltN : (a - 100 ^ t) + (scaleX (sOf t) - 1) * diff < scaleN (sOf t) := by
        have h1 : (scaleX (sOf t) - 1) * diff ≤ (m - 1) * diff := Nat.mul_le_mul_right diff (by omega)
        have hpow : 100 ^ (t + 1) = 100 ^ t + 99 * 100 ^ t := by rw [pow_succ]; ring
        have := hsOf_N t; omega
      obtain ⟨i, hiX, hcf⟩ := hcBlock_noX t (a - 100 ^ t) diff hdiff1 hX_ltN
      have him : i < m := lt_trans hiX hmX
      have hmem_hi : a + i * diff < 100 ^ (t + 1) := by
        have : i * diff ≤ (m - 1) * diff := Nat.mul_le_mul_right diff (by omega)
        omega
      have hblki : blk (a + i * diff) = t := hblk_eq (a + i * diff) t (by omega) hmem_hi
      have hsubi : a + i * diff - 100 ^ t = (a - 100 ^ t) + i * diff := by omega
      have hcoli : col (a + i * diff) = b_forbid := by
        dsimp [col, b_forbid]; rw [hblki, hsubi, hcf]; split_ifs <;> rfl
      have hmono_i := hmono i him
      rw [hcoli] at hmono_i
      exact hcol_eq hmono_i.symm
  refine ⟨col, fun ε hε => ?_⟩
  obtain ⟨T₀, hX_subpoly⟩ := scaleX_block_subpoly hε
  let C : ℝ := max (((100 ^ (T₀ + 4) : ℕ) : ℝ)) (3 * ((10000 : ℝ) ^ ε) + 100000)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun a d k ha hd hmono => ?_⟩
  have ha_ge1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_pow_ge1 : (1 : ℝ) ≤ (a : ℝ) ^ ε := Real.one_le_rpow ha_ge1R (le_of_lt hε)
  by_cases hk_small : k ≤ 100000
  · have h1 : (k : ℝ) ≤ 100000 := by exact_mod_cast hk_small
    have h10k_nn : (0 : ℝ) ≤ (10000 : ℝ) ^ ε := Real.rpow_nonneg (by norm_num) ε
    have h2 : (100000 : ℝ) ≤ C := le_trans (by linarith) (le_max_right _ _)
    nlinarith
  push Not at hk_small
  let t_min : ℕ := blk a
  let t_max : ℕ := blk (a + (k - 1) * d)
  by_cases ht_small : t_max < T₀ + 3
  · have hhi : a + (k - 1) * d < 100 ^ (t_max + 1) := (hblk_bounds (a + (k - 1) * d) (by omega)).2
    have hpow : 100 ^ (t_max + 1) ≤ 100 ^ (T₀ + 4) := Nat.pow_le_pow_right (by omega) (by omega)
    have hk_le : k ≤ 100 ^ (T₀ + 4) := by
      have : k - 1 ≤ (k - 1) * d := Nat.le_mul_of_pos_right (k - 1) hd
      omega
    have h1 : (k : ℝ) ≤ ((100 ^ (T₀ + 4) : ℕ) : ℝ) := by exact_mod_cast hk_le
    have h2 : ((100 ^ (T₀ + 4) : ℕ) : ℝ) ≤ C := le_max_left _ _
    have h3 : (k : ℝ) ≤ C := h1.trans h2
    have h4 : C * 1 ≤ C * (a : ℝ) ^ ε := mul_le_mul_of_nonneg_left ha_pow_ge1 (le_of_lt hC_pos)
    linarith
  push Not at ht_small
  -- Case 3: `k > 100000` and `t_max ≥ T₀ + 3`!
  -- Show `t_max ≤ t_min + 2`: if `t_min + 3 ≤ t_max`, then `d < 10 * 100^(t_max - 2)` so the AP hits
  -- a monochromatic 3-AP inside BOTH `I_{t_max - 2}` and `I_{t_max - 1}` (one even, one odd) -> contradiction!
  have ht_close : t_max ≤ t_min + 2 := by
    by_contra hfar; push Not at hfar
    have hhi : a + (k - 1) * d < 100 ^ (t_max + 1) := (hblk_bounds (a + (k - 1) * d) (by omega)).2
    have hd_small : d < 10 * 100 ^ (t_max - 2) := by
      have hpow : 100 ^ (t_max + 1) = 1000000 * 100 ^ (t_max - 2) := by
        have heq : t_max + 1 = (t_max - 2) + 3 := by omega
        rw [heq, pow_add]; ring
      have hmul : 100000 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    -- Helper: for any `t` with `t_min + 1 ≤ t ≤ t_max - 1` and `3 * d < 99 * 100^t`, the AP contains
    -- a monochromatic 3-AP inside `I_t`!
    have hhit_3AP : ∀ t : ℕ, t_min + 1 ≤ t → t ≤ t_max - 1 → 3 * d < 99 * 100 ^ t →
        ∃ a' : ℕ, 100 ^ t ≤ a' ∧ a' + 2 * d < 100 ^ (t + 1) ∧
          col a' = col a ∧ col (a' + d) = col a ∧ col (a' + 2 * d) = col a := by
      intro t hlo_t hhi_t h3d
      have ha_lt : a < 100 ^ t := by
        have h1 : a < 100 ^ (t_min + 1) := (hblk_bounds a ha).2
        have h2 : 100 ^ (t_min + 1) ≤ 100 ^ t := Nat.pow_le_pow_right (by omega) hlo_t
        exact lt_of_lt_of_le h1 h2
      have hend_ge : 100 ^ (t + 1) ≤ a + (k - 1) * d := by
        have h1 : 100 ^ t_max ≤ a + (k - 1) * d := (hblk_bounds (a + (k - 1) * d) (by omega)).1
        have h2 : 100 ^ (t + 1) ≤ 100 ^ t_max := Nat.pow_le_pow_right (by omega) (by omega)
        exact le_trans h2 h1
      -- Pick the smallest `i` with `100^t ≤ a + i * d`: `i = (100^t - a + d - 1) / d`!
      let i₀ : ℕ := (100 ^ t - a + d - 1) / d
      have hi₀_lo : 100 ^ t ≤ a + i₀ * d := by
        have h1 : 100 ^ t - a + d - 1 < (i₀ + 1) * d := by
          have := Nat.lt_mul_div_succ (100 ^ t - a + d - 1) hd; rwa [mul_comm] at this
        have h2 : (i₀ + 1) * d = i₀ * d + d := by ring
        omega
      have hi₀_ub : a + i₀ * d < 100 ^ t + d := by
        have h1 : i₀ * d ≤ 100 ^ t - a + d - 1 := Nat.div_mul_le_self _ d
        omega
      have hi₀_2lt : a + i₀ * d + 2 * d < 100 ^ (t + 1) := by
        have hpow : 100 ^ (t + 1) = 100 ^ t + 99 * 100 ^ t := by rw [pow_succ]; ring
        omega
      have hi₀_2k : i₀ + 2 < k := by
        have h1 : a + (i₀ + 2) * d < a + (k - 1) * d := by
          have : a + (i₀ + 2) * d = a + i₀ * d + 2 * d := by ring
          omega
        have h2 : (i₀ + 2) * d < (k - 1) * d := by omega
        have h3 : i₀ + 2 < k - 1 := Nat.lt_of_mul_lt_mul_right h2
        omega
      refine ⟨a + i₀ * d, hi₀_lo, hi₀_2lt, hmono i₀ (by omega), ?_, ?_⟩
      · have heq : a + i₀ * d + d = a + (i₀ + 1) * d := by ring
        rw [heq]; exact hmono (i₀ + 1) (by omega)
      · have heq : a + i₀ * d + 2 * d = a + (i₀ + 2) * d := by ring
        rw [heq]; exact hmono (i₀ + 2) hi₀_2k
    have h3d1 : 3 * d < 99 * 100 ^ (t_max - 2) := by omega
    have h3d2 : 3 * d < 99 * 100 ^ (t_max - 1) := by
      have : 100 ^ (t_max - 2) ≤ 100 ^ (t_max - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    obtain ⟨a₁, ha₁_lo, ha₁_hi, h10, h11, h12⟩ := hhit_3AP (t_max - 2) (by omega) (by omega) h3d1
    obtain ⟨a₂, ha₂_lo, ha₂_hi, h20, h21, h22⟩ := hhit_3AP (t_max - 1) (by omega) (by omega) h3d2
    -- One of `t_max - 2`, `t_max - 1` is even and the other is odd, so one forbids `col a`!
    by_cases hpar : (t_max - 2) % 2 = 0
    · have hpar2 : (t_max - 1) % 2 ≠ 0 := by omega
      cases hca : col a
      · rw [hca] at h10 h11 h12
        exact hno_bad3 (t_max - 2) a₁ d hd ha₁_lo ha₁_hi (by simp [hpar, h10, h11, h12])
      · rw [hca] at h20 h21 h22
        exact hno_bad3 (t_max - 1) a₂ d hd ha₂_lo ha₂_hi (by simp [hpar2, h20, h21, h22])
    · have hpar2 : (t_max - 1) % 2 = 0 := by omega
      cases hca : col a
      · rw [hca] at h20 h21 h22
        exact hno_bad3 (t_max - 1) a₂ d hd ha₂_lo ha₂_hi (by simp [hpar2, h20, h21, h22])
      · rw [hca] at h10 h11 h12
        exact hno_bad3 (t_max - 2) a₁ d hd ha₁_lo ha₁_hi (by simp [hpar, h10, h11, h12])
  -- Now `t_min ≤ t_max ≤ t_min + 2`, so every term `a + i * d` (`i < k`) lies in
  -- `I_{t_min} ∪ I_{t_min + 1} ∪ I_{t_min + 2}`!
  -- By pigeonhole, one of `s ∈ {t_min, t_min + 1, t_min + 2}` contains at least `⌈k / 3⌉` terms,
  -- and because `i ↦ a + i * d` is strictly increasing, the indices in `I_s` form a contiguous sub-AP!
  let cnt (r : ℕ) : ℕ := ((Finset.range k).filter fun i => blk (a + i * d) = r).card
  have hsum_cnt : k = cnt t_min + cnt (t_min + 1) + cnt (t_min + 2) := by
    have hcov : Finset.range k =
        ((Finset.range k).filter fun i => blk (a + i * d) = t_min) ∪
        (((Finset.range k).filter fun i => blk (a + i * d) = t_min + 1) ∪
         ((Finset.range k).filter fun i => blk (a + i * d) = t_min + 2)) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun hi => ?_, fun h => by rcases h with h | h | h <;> exact h.1⟩
      have hlo_b : t_min ≤ blk (a + i * d) := Nat.log_mono_right (by omega)
      have hhi_b : blk (a + i * d) ≤ t_max := Nat.log_mono_right (by
        have : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega)
      have h3 : blk (a + i * d) = t_min ∨ blk (a + i * d) = t_min + 1 ∨ blk (a + i * d) = t_min + 2 := by omega
      rcases h3 with h | h | h
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr (Or.inl ⟨hi, h⟩)
      · exact Or.inr (Or.inr ⟨hi, h⟩)
    have hd1 : Disjoint ((Finset.range k).filter fun i => blk (a + i * d) = t_min)
        (((Finset.range k).filter fun i => blk (a + i * d) = t_min + 1) ∪
         ((Finset.range k).filter fun i => blk (a + i * d) = t_min + 2)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_filter] at h1
      simp only [Finset.mem_union, Finset.mem_filter] at h2
      rcases h2 with h2 | h2 <;> omega
    have hd2 : Disjoint ((Finset.range k).filter fun i => blk (a + i * d) = t_min + 1)
        ((Finset.range k).filter fun i => blk (a + i * d) = t_min + 2) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_filter] at h1 h2; omega
    have hcard := congrArg Finset.card hcov
    rw [Finset.card_range, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2] at hcard
    dsimp [cnt]; omega
  -- For any `r`, `cnt r ≤ max 3 (scaleX (sOf r))`!
  have hcnt_le : ∀ r : ℕ, cnt r ≤ max 3 (scaleX (sOf r)) := by
    intro r
    let S := (Finset.range k).filter fun i => blk (a + i * d) = r
    by_cases hemp : S = ∅
    · have : cnt r = 0 := by change S.card = 0; rw [hemp]; rfl
      omega
    have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    let i_lo : ℕ := S.min' hne
    let i_hi : ℕ := S.max' hne
    have hlo_mem : i_lo ∈ S := Finset.min'_mem S hne
    have hhi_mem : i_hi ∈ S := Finset.max'_mem S hne
    have hle_hi : i_lo ≤ i_hi := Finset.min'_le S i_hi hhi_mem
    have hcnt_sub : cnt r ≤ i_hi - i_lo + 1 := by
      have hsub : S ⊆ Finset.Icc i_lo i_hi := fun i hi =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le S i hi, Finset.le_max' S i hi⟩
      have h := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h
      change S.card ≤ i_hi - i_lo + 1
      omega
    let m : ℕ := i_hi - i_lo + 1
    have hlo_b : 100 ^ r ≤ a + i_lo * d := by
      have hbr := (Finset.mem_filter.mp hlo_mem).2
      rw [← hbr]; exact (hblk_bounds (a + i_lo * d) (by omega)).1
    have hhi_b : (a + i_lo * d) + (m - 1) * d < 100 ^ (r + 1) := by
      have hbr := (Finset.mem_filter.mp hhi_mem).2
      have heq : (a + i_lo * d) + (m - 1) * d = a + i_hi * d := by
        dsimp [m]; have : i_lo + (i_hi - i_lo) = i_hi := by omega
        calc (a + i_lo * d) + (i_hi - i_lo + 1 - 1) * d = a + (i_lo + (i_hi - i_lo)) * d := by
              rw [Nat.add_sub_cancel, add_mul, add_assoc]
          _ = a + i_hi * d := by rw [this]
      rw [heq, ← hbr]; exact (hblk_bounds (a + i_hi * d) (by omega)).2
    have hmono_sub : IsMonoAP col (a + i_lo * d) d m := by
      intro j hj
      have hhi_lt : i_hi < k := Finset.mem_range.mp (Finset.mem_filter.mp hhi_mem).1
      have h1 : a + i_lo * d + j * d = a + (i_lo + j) * d := by ring
      rw [h1, hmono (i_lo + j) (by dsimp [m] at hj; omega), hmono i_lo (by omega)]
    exact le_trans hcnt_sub (hno_long_in_block r (a + i_lo * d) d m hd hlo_b hhi_b hmono_sub)
  -- Since `t_max ≥ T₀ + 3` and `t_max ≤ t_min + 2`, we have `T₀ ≤ t_min` (hence `T₀ ≤ t_min + 1, t_min + 2`)!
  have htmin_ge : T₀ ≤ t_min := by omega
  have hbd_r : ∀ r : ℕ, t_min ≤ r → r ≤ t_min + 2 → (cnt r : ℝ) ≤ ((10000 : ℝ) ^ ε) * (a : ℝ) ^ ε := by
    intro r hlo_r hhi_r
    have hr_T₀ : T₀ ≤ r := le_trans htmin_ge hlo_r
    have hX_le := hX_subpoly r hr_T₀
    have h3_le : (3 : ℝ) ≤ (scaleX (sOf r) : ℝ) := by
      have : 3 ≤ scaleX (sOf r) := by
        dsimp [scaleX]
        have hs := hsOf_ge r
        exact le_trans (by nlinarith : 3 ≤ 100 * (sOf r) ^ 2) (Nat.le_self_pow (by nlinarith) _)
      exact_mod_cast this
    have hmax_le : ((max 3 (scaleX (sOf r)) : ℕ) : ℝ) ≤ (scaleX (sOf r) : ℝ) := by
      rw [Nat.cast_max]; exact max_le h3_le le_rfl
    have h100r_le : ((100 ^ r : ℕ) : ℝ) ≤ 10000 * (a : ℝ) := by
      have ha_lo : 100 ^ t_min ≤ a := (hblk_bounds a ha).1
      have hpow : 100 ^ r ≤ 10000 * 100 ^ t_min := by
        have h1 : 100 ^ r ≤ 100 ^ (t_min + 2) := Nat.pow_le_pow_right (by omega) hhi_r
        have h2 : 100 ^ (t_min + 2) = 10000 * 100 ^ t_min := by rw [pow_add]; ring
        omega
      exact_mod_cast (le_trans hpow (Nat.mul_le_mul_left 10000 ha_lo))
    calc (cnt r : ℝ) ≤ ((max 3 (scaleX (sOf r)) : ℕ) : ℝ) := by exact_mod_cast hcnt_le r
      _ ≤ (scaleX (sOf r) : ℝ) := hmax_le
      _ ≤ ((100 ^ r : ℕ) : ℝ) ^ ε := hX_le
      _ ≤ (10000 * (a : ℝ)) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) h100r_le (le_of_lt hε)
      _ = (10000 : ℝ) ^ ε * (a : ℝ) ^ ε := Real.mul_rpow (by norm_num) (by linarith)
  have hk_sumR : (k : ℝ) = (cnt t_min : ℝ) + (cnt (t_min + 1) : ℝ) + (cnt (t_min + 2) : ℝ) := by
    exact_mod_cast hsum_cnt
  have hb0 := hbd_r t_min le_rfl (by omega)
  have hb1 := hbd_r (t_min + 1) (by omega) (by omega)
  have hb2 := hbd_r (t_min + 2) (by omega) le_rfl
  have hC_ge : 3 * (10000 : ℝ) ^ ε ≤ C := le_trans (by linarith) (le_max_right _ _)
  have ha_nn : 0 ≤ (a : ℝ) ^ ε := Real.rpow_nonneg (by linarith) ε
  calc (k : ℝ) = (cnt t_min : ℝ) + (cnt (t_min + 1) : ℝ) + (cnt (t_min + 2) : ℝ) := hk_sumR
    _ ≤ 3 * (10000 : ℝ) ^ ε * (a : ℝ) ^ ε := by linarith
    _ ≤ C * (a : ℝ) ^ ε := mul_le_mul_of_nonneg_right hC_ge ha_nn

end JSP000817
