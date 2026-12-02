import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# JSP-000751 (Erdős Problem #903) — Clean-Room Lean 4 Formalization

**Problem statement ([Er82e]; Erdős–Fowler–Sós–Wilson [EFSW85, Theorem 2]; Erdős #903):**
Let `n = p² + p + 1` (for any positive integer `p`; in particular any prime power `p`), and let
`A₁, ..., A_t ⊆ {1, ..., n}` be a nontrivial pairwise balanced design / 2-design / linear space
(every block has `2 ≤ |A_i| < n` and every pair of distinct points lies in a unique block `A_i`).
If `t > n`, then `t ≥ n + p` (equivalently, no 2-design on `p² + p + 1` points has `t` blocks
with `p² + p + 1 < t < p² + 2p + 1`).

**Proof architecture (original clean-room formalization of the algebraic proof in [EFSW85]):**
1. **Stanton–Kalbfleisch inequality** (proved from first principles via Finset double counting
   and Cauchy–Schwarz): if a 2-design on `v` points and `b` blocks has a block of size `l`,
   then `(b - 1)(v - 1) ≥ l² (v - l)`.
2. **Lemma 1 (Max block size ≤ p + 1):** Under `v = p² + p + 1` and `v < b < v + p` (hence
   `p ≥ 2`), every block has size `|A_i| ≤ p + 1` (combining Stanton–Kalbfleisch for `3l ≤ 2v`
   with direct line counting from two off-block points for `3l > 2v`).
3. **Lemmas 2 & 3 (Min degree ≥ p + 1 & All-degree-(p+1) block forces b = v):**
   Every point has degree `r_x ≥ p + 1`, with equality iff every block through `x` has size
   `p + 1`. Consequently, any block all of whose points have degree `p + 1` accounts for all
   pairs on `p² + p + 1` blocks, forcing `b = v`.
4. **Lemma 4 (Existence of a degree-(p+1) point):** If every point had degree `≥ p + 2`,
   counting incidences forces a block of size `p + 1`, which then meets at least `(p + 1)²`
   other blocks, yielding `b ≥ p² + 2p + 2 > p² + 2p`, contradiction.
5. **Algebraic Rank / Quadratic-Form Contradiction ([EFSW85, p. 137]):**
   Let `N : (Fin b → ℝ) →ₗ[ℝ] (Fin v → ℝ)` be the incidence map and `M = N ∘ Nᵀ = Δ + J`
   where `Δ = diag(r_x - 1)`. Explicit Sherman–Morrison inversion shows `N` is surjective, so
   `finrank (ker N) = b - v ≤ p - 1`. Fixing a point `x₀` of degree `p + 1` with incident
   block set `𝔽` (`|𝔽| = p + 1`), the projection `Q = I - Nᵀ M⁻¹ N` maps the `p`-dimensional
   zero-sum subspace supported on `𝔽` into `ker N`, hence has a nonzero kernel vector `u`.
   Evaluating `∑_{i ∈ 𝔽} u_i (Q u)_i = ∑_{i ∈ 𝔽} β_i u_i² + σ (∑_{i ∈ 𝔽} α_i u_i)² = 0`
   with `β_i ≥ 0` and `σ > 0` forces `β_i = 0` for some `i ∈ 𝔽`, so every point of `A_i` has
   degree `p + 1`, contradicting `b > v` via Lemma 2.
-/

namespace JSP000751

open scoped BigOperators

/-! ### 1. Pairwise Balanced Design (2-Design / Linear Space) Definition -/

/-- A nontrivial 2-design (pairwise balanced design / linear space) on `Fin v` with `b` blocks:
    every block has size `2 ≤ |A i| < v`, and every pair of distinct points `x ≠ y` lies in a
    unique block `A i`. -/
structure LinearSpace (v b : ℕ) where
  blocks : Fin b → Finset (Fin v)
  card_ge_two : ∀ i : Fin b, 2 ≤ (blocks i).card
  card_lt_v : ∀ i : Fin b, (blocks i).card < v
  unique_block : ∀ x y : Fin v, x ≠ y → ∃! i : Fin b, x ∈ blocks i ∧ y ∈ blocks i

namespace LinearSpace

variable {v b : ℕ} (D : LinearSpace v b)

/-- The set of blocks incident to a point `x`. -/
def incident (x : Fin v) : Finset (Fin b) :=
  Finset.univ.filter fun i => x ∈ D.blocks i

/-- The degree `r_x` of a point `x`: number of blocks containing `x`. -/
def deg (x : Fin v) : ℕ :=
  (D.incident x).card

/-- Distinct blocks intersect in at most one point. -/
lemma eq_of_mem_mem {i j : Fin b} {x y : Fin v} (hxy : x ≠ y)
    (hxi : x ∈ D.blocks i) (hyi : y ∈ D.blocks i)
    (hxj : x ∈ D.blocks j) (hyj : y ∈ D.blocks j) : i = j := by
  obtain ⟨k, _, huniq⟩ := D.unique_block x y hxy
  exact (huniq i ⟨hxi, hyi⟩).trans (huniq j ⟨hxj, hyj⟩).symm

/-- The blocks through `x` partition `univ.erase x` via `B.erase x`. -/
lemma biUnion_erase_incident (x : Fin v) :
    (D.incident x).biUnion (fun i => (D.blocks i).erase x) = Finset.univ.erase x := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, incident,
    Finset.mem_filter, true_and]
  constructor
  · rintro ⟨_, _, hyx, _⟩; exact hyx
  · intro hyx
    obtain ⟨i, ⟨hxi, hyi⟩, _⟩ := D.unique_block x y (Ne.symm hyx)
    exact ⟨i, hxi, hyx, hyi⟩

lemma pairwiseDisjoint_erase_incident (x : Fin v) :
    Set.PairwiseDisjoint (D.incident x : Set (Fin b)) (fun i => (D.blocks i).erase x) := by
  intro i hi j hj hij
  rw [Function.onFun, Finset.disjoint_left]
  intro y hyi hyj
  have hxi : x ∈ D.blocks i := (Finset.mem_filter.mp hi).2
  have hxj : x ∈ D.blocks j := (Finset.mem_filter.mp hj).2
  have hyx : y ≠ x := (Finset.mem_erase.mp hyi).1
  exact hij (D.eq_of_mem_mem (Ne.symm hyx) hxi (Finset.mem_erase.mp hyi).2
    hxj (Finset.mem_erase.mp hyj).2)

/-- Fundamental degree identity: `∑_{i ∋ x} (|A_i| - 1) = v - 1`. -/
lemma sum_card_sub_one_incident (x : Fin v) :
    ∑ i ∈ D.incident x, ((D.blocks i).card - 1) = v - 1 := by
  have h1 : ∑ i ∈ D.incident x, ((D.blocks i).erase x).card = (Finset.univ.erase x).card := by
    rw [← Finset.card_biUnion (D.pairwiseDisjoint_erase_incident x), D.biUnion_erase_incident x]
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hxi : x ∈ D.blocks i := (Finset.mem_filter.mp hi).2
  rw [Finset.card_erase_of_mem hxi]

/-- Total ordered pairs covered by all blocks equals `v * (v - 1)`. -/
lemma sum_card_mul_sub_one :
    ∑ i : Fin b, (D.blocks i).card * ((D.blocks i).card - 1) = v * (v - 1) := by
  have hswap : ∑ x : Fin v, ∑ i ∈ D.incident x, ((D.blocks i).card - 1) =
      ∑ i : Fin b, (D.blocks i).card * ((D.blocks i).card - 1) := by
    have hl : ∀ x : Fin v, ∑ i ∈ D.incident x, ((D.blocks i).card - 1) =
        ∑ i : Fin b, if x ∈ D.blocks i then (D.blocks i).card - 1 else 0 := by
      intro x; simp [incident, Finset.sum_filter]
    simp_rw [hl]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    have hfilt : (Finset.univ.filter fun x : Fin v => x ∈ D.blocks i) = D.blocks i := by
      ext x; simp
    rw [hfilt]
  rw [← hswap]
  simp_rw [D.sum_card_sub_one_incident]
  simp

/-- Incidence double counting: `∑ i, |A_i| = ∑ x, deg x`. -/
lemma sum_card_eq_sum_deg :
    ∑ i : Fin b, (D.blocks i).card = ∑ x : Fin v, D.deg x := by
  have h1 : ∀ i : Fin b, (D.blocks i).card = ∑ x : Fin v, if x ∈ D.blocks i then 1 else 0 := by
    intro i; simp
  have h2 : ∀ x : Fin v, D.deg x = ∑ i : Fin b, if x ∈ D.blocks i then 1 else 0 := by
    intro x; simp [deg, incident]
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-! ### 2. Stanton–Kalbfleisch Inequality -/

/-- **Stanton–Kalbfleisch Inequality:** For any block `A₀` of size `l` in a 2-design on `v`
    points and `b` blocks, `l² * (v - l) ≤ (b - 1) * (v - 1)`. -/
lemma stanton_kalbfleisch (i₀ : Fin b) :
    (D.blocks i₀).card ^ 2 * (v - (D.blocks i₀).card) ≤ (b - 1) * (v - 1) := by
  let A₀ := D.blocks i₀
  let l := A₀.card
  let comp := Finset.univ \ A₀
  have hcomp_card : comp.card = v - l := by
    dsimp only [comp, l]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ A₀),
      Finset.card_univ, Fintype.card_fin]
  have hcomp_pos : 0 < v - l := by
    have := D.card_lt_v i₀; dsimp only [l, A₀]; omega
  -- `M` = blocks other than `i₀` that meet `A₀`.
  let M : Finset (Fin b) := (Finset.univ.erase i₀).filter fun i => (D.blocks i ∩ A₀).Nonempty
  have hM_card : M.card ≤ b - 1 := by
    calc M.card ≤ (Finset.univ.erase i₀).card := Finset.card_filter_le _ _
      _ = b - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  -- Every block `i ∈ M` meets `A₀` in a unique point.
  have hM_inter_one : ∀ i ∈ M, (D.blocks i ∩ A₀).card = 1 := by
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
    rw [Finset.card_eq_one]
    refine ⟨x, ?_⟩
    ext y
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hyi, hyA⟩
      by_contra hyx
      exact hne (D.eq_of_mem_mem hyx hyi (Finset.mem_inter.mp hx).1 hyA (Finset.mem_inter.mp hx).2)
    · rintro rfl; exact Finset.mem_inter.mp hx
  -- Let `m i := (D.blocks i \ A₀).card` for `i ∈ M`.
  let m : Fin b → ℕ := fun i => (D.blocks i \ A₀).card
  -- Identity 1: `∑_{i ∈ M} m i = l * (v - l)`.
  have hsum_m : ∑ i ∈ M, m i = l * (v - l) := by
    have hlhs : ∑ i ∈ M, m i = ∑ i ∈ M, ∑ y ∈ comp, if y ∈ D.blocks i then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [m]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_filter, comp, Finset.mem_univ, true_and]
      tauto
    rw [hlhs, Finset.sum_comm]
    have hinner : ∀ y ∈ comp, (∑ i ∈ M, if y ∈ D.blocks i then 1 else 0) = l := by
      intro y hy
      have hyA : y ∉ A₀ := (Finset.mem_sdiff.mp hy).2
      -- Map each `x ∈ A₀` to the unique block containing `x` and `y`.
      let g : Fin v → Fin b := fun x =>
        if h : x ∈ A₀ then Classical.choose (D.unique_block x y (fun hxy => hyA (hxy ▸ h)))
        else i₀
      have hg_spec : ∀ x (hx : x ∈ A₀), x ∈ D.blocks (g x) ∧ y ∈ D.blocks (g x) := by
        intro x hx
        dsimp only [g]
        simp only [hx, ↓reduceDIte]
        exact (Classical.choose_spec (D.unique_block x y (fun hxy => hyA (hxy ▸ hx)))).1
      have hg_inj : Set.InjOn g (A₀ : Set (Fin v)) := by
        intro x₁ hx₁ x₂ hx₂ hEq
        by_contra hne
        have h1 := hg_spec x₁ hx₁
        have h2 := hg_spec x₂ hx₂
        rw [← hEq] at h2
        have hblock := D.eq_of_mem_mem hne h1.1 h2.1 hx₁ hx₂
        rw [hblock] at h1
        exact hyA h1.2
      have himg : M.filter (fun i => y ∈ D.blocks i) = A₀.image g := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hiM, hyi⟩
          obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hiM).2
          have hxA : x ∈ A₀ := (Finset.mem_inter.mp hx).2
          have hxi : x ∈ D.blocks i := (Finset.mem_inter.mp hx).1
          refine ⟨x, hxA, ?_⟩
          have hg := hg_spec x hxA
          exact D.eq_of_mem_mem (fun hxy => hyA (by rwa [← hxy])) hg.1 hg.2 hxi hyi
        · rintro ⟨x, hxA, rfl⟩
          have hg := hg_spec x hxA
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ⟨x, Finset.mem_inter.mpr ⟨hg.1, hxA⟩⟩⟩, hg.2⟩
          intro hEq
          rw [hEq] at hg
          exact hyA hg.2
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, himg,
        Finset.card_image_of_injOn hg_inj]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hcomp_card, mul_comm]
  -- Identity 2: `∑_{i ∈ M} m i * (m i - 1) ≤ (v - l) * (v - l - 1)`.
  have hsum_m2 : ∑ i ∈ M, m i * (m i - 1) ≤ (v - l) * (v - l - 1) := by
    let offDiag : Fin b → Finset (Fin v × Fin v) := fun i => (D.blocks i \ A₀).offDiag
    have hdisj : Set.PairwiseDisjoint (M : Set (Fin b)) offDiag := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpi hpj
      simp only [offDiag, Finset.mem_offDiag, Finset.mem_sdiff] at hpi hpj
      exact hij (D.eq_of_mem_mem hpi.2.2 hpi.1.1 hpi.2.1.1 hpj.1.1 hpj.2.1.1)
    have hsub : M.biUnion offDiag ⊆ comp.offDiag := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
      simp only [offDiag, Finset.mem_offDiag, Finset.mem_sdiff, comp, Finset.mem_univ,
        true_and] at hpi ⊢
      exact ⟨hpi.1.2, hpi.2.1.2, hpi.2.2⟩
    have hcard_le : (M.biUnion offDiag).card ≤ comp.offDiag.card := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj] at hcard_le
    have h1 : ∀ i : Fin b, (offDiag i).card = m i * (m i - 1) := by
      intro i
      dsimp only [offDiag, m]
      rw [Finset.offDiag_card, Nat.mul_sub, mul_one]
    have h2 : comp.offDiag.card = (v - l) * (v - l - 1) := by
      rw [Finset.offDiag_card, hcomp_card, ← Nat.mul_sub_one]
    simpa [h1, h2] using hcard_le
  -- Cauchy–Schwarz on `m : M → ℕ` via `∑_{i, j} (m i - m j)^2 ≥ 0`.
  have hcs : (∑ i ∈ M, m i) ^ 2 ≤ M.card * ∑ i ∈ M, m i ^ 2 := by
    have hcs_real : ((∑ i ∈ M, (m i : ℝ)) ^ 2) ≤ (M.card : ℝ) * ∑ i ∈ M, (m i : ℝ) ^ 2 := by
      have hnn : 0 ≤ ∑ i ∈ M, ∑ j ∈ M, ((m i : ℝ) - (m j : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ i ∈ M, ∑ j ∈ M, ((m i : ℝ) - (m j : ℝ)) ^ 2 =
          2 * ((M.card : ℝ) * ∑ i ∈ M, (m i : ℝ) ^ 2 - (∑ i ∈ M, (m i : ℝ)) ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_mul]
        rw [← Finset.mul_sum]
        ring
      linarith
    exact_mod_cast hcs_real
  have hsum_sq : ∑ i ∈ M, m i ^ 2 ≤ (v - l) * (v - 1) := by
    have hdecomp : ∑ i ∈ M, m i ^ 2 = (∑ i ∈ M, m i * (m i - 1)) + ∑ i ∈ M, m i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hmi : m i with
      | zero => simp
      | succ k => simp; ring
    rw [hdecomp, hsum_m]
    have hle : (v - l) * (v - l - 1) + l * (v - l) = (v - l) * (v - 1) := by
      have h1 : l ≤ v - 1 := by have := D.card_lt_v i₀; omega
      zify [h1, show l ≤ v by omega, show 1 ≤ v - l by omega, show 1 ≤ v by omega]
      ring
    omega
  have hmul : (l * (v - l)) ^ 2 ≤ (b - 1) * ((v - l) * (v - 1)) := by
    calc (l * (v - l)) ^ 2
        = (∑ i ∈ M, m i) ^ 2 := by rw [hsum_m]
      _ ≤ M.card * ∑ i ∈ M, m i ^ 2 := hcs
      _ ≤ (b - 1) * ((v - l) * (v - 1)) := Nat.mul_le_mul hM_card hsum_sq
  have hmul' : (l ^ 2 * (v - l)) * (v - l) ≤ ((b - 1) * (v - 1)) * (v - l) := by
    calc (l ^ 2 * (v - l)) * (v - l) = (l * (v - l)) ^ 2 := by ring
      _ ≤ (b - 1) * ((v - l) * (v - 1)) := hmul
      _ = ((b - 1) * (v - 1)) * (v - l) := by ring
  exact Nat.le_of_mul_le_mul_right hmul' hcomp_pos

/-! ### 3. Lemmas 1–4 of Erdős–Fowler–Sós–Wilson [EFSW85] -/

/-- **Lemma 1:** For `v = p² + p + 1` and `v < b < v + p`, every block has size at most `p + 1`. -/
lemma card_le_add_one {p : ℕ} (D : LinearSpace (p ^ 2 + p + 1) b)
    (hb_gt : p ^ 2 + p + 1 < b) (hb_lt : b < p ^ 2 + 2 * p + 1) (i₀ : Fin b) :
    (D.blocks i₀).card ≤ p + 1 := by
  have hp2 : 2 ≤ p := by
    by_contra hlt
    have : p = 0 ∨ p = 1 := by omega
    rcases this with rfl | rfl <;> omega
  let v := p ^ 2 + p + 1
  let A₀ := D.blocks i₀
  let l := A₀.card
  by_contra hgt
  have hl_ge : p + 2 ≤ l := by dsimp only [l, A₀]; omega
  have hl_lt : l < v := D.card_lt_v i₀
  -- Subcase 1: `l = v - 1` (near pencil forces `b = v`, contradicting `b > v`).
  by_cases hnp : l = v - 1
  · have hcomp_card : (Finset.univ \ A₀).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ A₀),
        Finset.card_univ, Fintype.card_fin]
      dsimp only [v, l] at hnp ⊢
      omega
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcomp_card
    have hz_not : z ∉ A₀ := (Finset.mem_sdiff.mp (hz_eq ▸ Finset.mem_singleton_self z)).2
    have hother_sub : ∀ i : Fin b, i ≠ i₀ → z ∈ D.blocks i := by
      intro i hne
      by_contra hzi
      have hgt1 : 1 < (D.blocks i).card := by have := D.card_ge_two i; omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt1
      have hxA : x ∈ A₀ := by
        by_contra hxA'
        have hxmem : x ∈ Finset.univ \ A₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA'⟩
        rw [hz_eq, Finset.mem_singleton] at hxmem
        exact hzi (hxmem ▸ hx)
      have hyA : y ∈ A₀ := by
        by_contra hyA'
        have hymem : y ∈ Finset.univ \ A₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyA'⟩
        rw [hz_eq, Finset.mem_singleton] at hymem
        exact hzi (hymem ▸ hy)
      exact hne (D.eq_of_mem_mem hxy hx hy hxA hyA)
    have hdeg_z : D.deg z ≤ v - 1 := by
      have h1 := D.sum_card_sub_one_incident z
      have h2 : D.deg z ≤ ∑ i ∈ D.incident z, ((D.blocks i).card - 1) := by
        calc D.deg z = ∑ _i ∈ D.incident z, 1 := by simp [deg]
          _ ≤ ∑ i ∈ D.incident z, ((D.blocks i).card - 1) :=
              Finset.sum_le_sum fun i _ => by have := D.card_ge_two i; omega
      omega
    have hb_le : b ≤ D.deg z + 1 := by
      have huniv : (Finset.univ : Finset (Fin b)) ⊆ insert i₀ (D.incident z) := by
        intro i _
        by_cases h : i = i₀
        · rw [h]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hother_sub i h⟩)
      have hc := Finset.card_le_card huniv
      rw [Finset.card_univ, Fintype.card_fin] at hc
      have hle := Finset.card_insert_le i₀ (D.incident z)
      dsimp only [deg]
      omega
    dsimp only [v] at hdeg_z
    omega
  -- Subcase 2: `3 * l ≤ 2 * v` -> Stanton–Kalbfleisch inequality contradicts `b ≤ p² + 2p`.
  · by_cases hsmall : 3 * l ≤ 2 * v
    · have hsk : l ^ 2 * (v - l) ≤ (b - 1) * (v - 1) := D.stanton_kalbfleisch i₀
      have hmono : (p + 2) ^ 2 * (v - (p + 2)) ≤ l ^ 2 * (v - l) := by
        have hdiff_nonneg : (0 : ℤ) ≤
            (l : ℤ) ^ 2 * ((v : ℤ) - (l : ℤ)) - ((p : ℤ) + 2) ^ 2 * ((v : ℤ) - ((p : ℤ) + 2)) := by
          have hfac : (l : ℤ) ^ 2 * ((v : ℤ) - (l : ℤ)) -
              ((p : ℤ) + 2) ^ 2 * ((v : ℤ) - ((p : ℤ) + 2)) =
              ((l : ℤ) - ((p : ℤ) + 2)) *
                (((l : ℤ) + ((p : ℤ) + 2)) * ((v : ℤ) - (l : ℤ)) - ((p : ℤ) + 2) ^ 2) := by
            ring
          rw [hfac]
          have h1 : (0 : ℤ) ≤ (l : ℤ) - ((p : ℤ) + 2) := by omega
          have h2 : (0 : ℤ) ≤
              3 * (((l : ℤ) + ((p : ℤ) + 2)) * ((v : ℤ) - (l : ℤ)) - ((p : ℤ) + 2) ^ 2) := by
            have h3v : (v : ℤ) ≤ 3 * ((v : ℤ) - (l : ℤ)) := by omega
            have hl2 : 2 * ((p : ℤ) + 2) ≤ (l : ℤ) + ((p : ℤ) + 2) := by omega
            have hv_eq : (v : ℤ) = (p : ℤ) ^ 2 + (p : ℤ) + 1 := by dsimp only [v]; push_cast; ring
            nlinarith [show (2 : ℤ) ≤ (p : ℤ) by omega]
          nlinarith
        have hv1 : p + 2 ≤ v := by dsimp only [v]; nlinarith
        have hv2 : l ≤ v := le_of_lt hl_lt
        zify [hv1, hv2]
        linarith
      have hsk_z : ((p : ℤ) + 2) ^ 2 * ((v : ℤ) - ((p : ℤ) + 2)) ≤ ((b : ℤ) - 1) * ((v : ℤ) - 1) := by
        have hle := le_trans hmono hsk
        have hv1 : p + 2 ≤ v := by dsimp only [v]; nlinarith
        have hb1 : 1 ≤ b := by omega
        have hv0 : 1 ≤ v := by dsimp only [v]; omega
        zify [hv1, hb1, hv0] at hle
        exact hle
      have hv_eq : (v : ℤ) = (p : ℤ) ^ 2 + (p : ℤ) + 1 := by dsimp only [v]; push_cast; ring
      have hb_le_z : (b : ℤ) ≤ (p : ℤ) ^ 2 + 2 * (p : ℤ) := by omega
      have hp_z : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
      nlinarith
    -- Subcase 3: `3 * l > 2 * v` and `l ≤ v - 2` -> 2 points off `A₀` force `b ≥ 2 * l > p² + 2p`.
    · have hl_le : l ≤ v - 2 := by omega
      have hcomp_ge : 2 ≤ (Finset.univ \ A₀).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ A₀),
          Finset.card_univ, Fintype.card_fin]
        dsimp only [v, l] at hl_le ⊢
        omega
      obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ A₀).card)
      have hy₁A : y₁ ∉ A₀ := (Finset.mem_sdiff.mp hy₁).2
      have hy₂A : y₂ ∉ A₀ := (Finset.mem_sdiff.mp hy₂).2
      obtain ⟨i₁₂, ⟨hy₁_12, hy₂_12⟩, _⟩ := D.unique_block y₁ y₂ hy12
      -- Map `x ∈ A₀` to the unique block joining `x` and `y₁` (resp. `y₂`).
      let f₁ : Fin v → Fin b := fun x =>
        if h : x ∈ A₀ then Classical.choose (D.unique_block x y₁ (fun hxy => hy₁A (hxy ▸ h))) else i₀
      let f₂ : Fin v → Fin b := fun x =>
        if h : x ∈ A₀ then Classical.choose (D.unique_block x y₂ (fun hxy => hy₂A (hxy ▸ h))) else i₀
      have hf₁_spec : ∀ x (hx : x ∈ A₀), x ∈ D.blocks (f₁ x) ∧ y₁ ∈ D.blocks (f₁ x) := by
        intro x hx; dsimp only [f₁]; simp only [hx, ↓reduceDIte]
        exact (Classical.choose_spec (D.unique_block x y₁ (fun hxy => hy₁A (hxy ▸ hx)))).1
      have hf₂_spec : ∀ x (hx : x ∈ A₀), x ∈ D.blocks (f₂ x) ∧ y₂ ∈ D.blocks (f₂ x) := by
        intro x hx; dsimp only [f₂]; simp only [hx, ↓reduceDIte]
        exact (Classical.choose_spec (D.unique_block x y₂ (fun hxy => hy₂A (hxy ▸ hx)))).1
      have hf₁_inj : Set.InjOn f₁ (A₀ : Set (Fin v)) := by
        intro x₁ hx₁ x₂ hx₂ hEq
        by_contra hne
        have h1 := hf₁_spec x₁ hx₁
        have h2 := hf₁_spec x₂ hx₂
        rw [← hEq] at h2
        have := D.eq_of_mem_mem hne h1.1 h2.1 hx₁ hx₂
        rw [this] at h1; exact hy₁A h1.2
      have hf₂_inj : Set.InjOn f₂ (A₀ : Set (Fin v)) := by
        intro x₁ hx₁ x₂ hx₂ hEq
        by_contra hne
        have h1 := hf₂_spec x₁ hx₁
        have h2 := hf₂_spec x₂ hx₂
        rw [← hEq] at h2
        have := D.eq_of_mem_mem hne h1.1 h2.1 hx₁ hx₂
        rw [this] at h1; exact hy₂A h1.2
      let S₁ : Finset (Fin b) := (A₀.image f₁).erase i₁₂
      let S₂ : Finset (Fin b) := (A₀.image f₂).erase i₁₂
      have hS₁_card : l - 1 ≤ S₁.card := by
        dsimp only [S₁]
        have := Finset.card_erase_le (s := A₀.image f₁) (a := i₁₂)
        have hsub1 : (A₀.image f₁).card - 1 ≤ ((A₀.image f₁).erase i₁₂).card := by
          by_cases hm : i₁₂ ∈ A₀.image f₁
          · rw [Finset.card_erase_of_mem hm]
          · rw [Finset.erase_eq_of_notMem hm]; omega
        rw [Finset.card_image_of_injOn hf₁_inj] at hsub1
        exact hsub1
      have hS₂_card : l - 1 ≤ S₂.card := by
        dsimp only [S₂]
        have hsub1 : (A₀.image f₂).card - 1 ≤ ((A₀.image f₂).erase i₁₂).card := by
          by_cases hm : i₁₂ ∈ A₀.image f₂
          · rw [Finset.card_erase_of_mem hm]
          · rw [Finset.erase_eq_of_notMem hm]; omega
        rw [Finset.card_image_of_injOn hf₂_inj] at hsub1
        exact hsub1
      have hdisj12 : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have hne12 : i ≠ i₁₂ := (Finset.mem_erase.mp hi1).1
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hi1).2
        obtain ⟨x₂, hx₂, hEq⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hi2).2
        have h1 := hf₁_spec x₁ hx₁
        have h2 := hf₂_spec x₂ hx₂
        rw [hEq] at h2
        exact hne12 (D.eq_of_mem_mem hy12 h1.2 h2.2 hy₁_12 hy₂_12)
      have hi₀_not1 : i₀ ∉ S₁ := by
        intro h
        obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
        have h1 := hf₁_spec x hx
        rw [hEq] at h1; exact hy₁A h1.2
      have hi₀_not2 : i₀ ∉ S₂ := by
        intro h
        obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
        have h2 := hf₂_spec x hx
        rw [hEq] at h2; exact hy₂A h2.2
      have hi₁₂_not1 : i₁₂ ∉ S₁ := Finset.notMem_erase _ _
      have hi₁₂_not2 : i₁₂ ∉ S₂ := Finset.notMem_erase _ _
      have hi₀_ne_12 : i₀ ≠ i₁₂ := by
        intro h; rw [← h] at hy₁_12; exact hy₁A hy₁_12
      have htot_le : (insert i₀ (insert i₁₂ (S₁ ∪ S₂))).card ≤ b := by
        calc (insert i₀ (insert i₁₂ (S₁ ∪ S₂))).card
            ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = b := by rw [Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_insert_of_notMem (by simp [hi₀_ne_12, hi₀_not1, hi₀_not2]),
        Finset.card_insert_of_notMem (by simp [hi₁₂_not1, hi₁₂_not2]),
        Finset.card_union_of_disjoint hdisj12] at htot_le
      have h2l : 2 * l ≤ b := by omega
      have : 6 * l ≤ 3 * b := by omega
      have : 4 * v < 6 * l := by omega
      dsimp only [v] at *
      nlinarith

/-- **Lemma 3 & Equality Characterization:** If every block has size `≤ p + 1` in a 2-design on
    `p² + p + 1` points (`p ≥ 1`), then every point has degree `r_x ≥ p + 1`, and `r_x = p + 1`
    iff every block through `x` has size `p + 1`. -/
lemma deg_ge_add_one {p : ℕ} (hp : 1 ≤ p) (D : LinearSpace (p ^ 2 + p + 1) b)
    (hmax : ∀ i : Fin b, (D.blocks i).card ≤ p + 1) (x : Fin (p ^ 2 + p + 1)) :
    p + 1 ≤ D.deg x := by
  have hsum := D.sum_card_sub_one_incident x
  have hle : ∑ i ∈ D.incident x, ((D.blocks i).card - 1) ≤ D.deg x * p := by
    calc ∑ i ∈ D.incident x, ((D.blocks i).card - 1)
        ≤ ∑ _i ∈ D.incident x, p := Finset.sum_le_sum fun i _ => by have := hmax i; omega
      _ = D.deg x * p := by simp [deg]
  have h1 : p ^ 2 + p ≤ D.deg x * p := by omega
  have h2 : (p + 1) * p ≤ D.deg x * p := by nlinarith
  exact Nat.le_of_mul_le_mul_right h2 (by omega)

lemma card_eq_add_one_of_deg_eq {p : ℕ} (hp : 1 ≤ p) (D : LinearSpace (p ^ 2 + p + 1) b)
    (hmax : ∀ i : Fin b, (D.blocks i).card ≤ p + 1)
    {x : Fin (p ^ 2 + p + 1)} (hdeg : D.deg x = p + 1)
    {i : Fin b} (hxi : x ∈ D.blocks i) :
    (D.blocks i).card = p + 1 := by
  by_contra hne
  have hlt : (D.blocks i).card - 1 < p := by have := hmax i; omega
  have hsum := D.sum_card_sub_one_incident x
  rw [Nat.add_sub_cancel] at hsum
  have hi_mem : i ∈ D.incident x := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
  have hstrict : ∑ j ∈ D.incident x, ((D.blocks j).card - 1) < ∑ _j ∈ D.incident x, p :=
    Finset.sum_lt_sum (fun j _ => by have := hmax j; omega) ⟨i, hi_mem, hlt⟩
  rw [Finset.sum_const, smul_eq_mul] at hstrict
  change _ < D.deg x * p at hstrict
  rw [hdeg] at hstrict
  nlinarith

/-- **Lemma 2:** If every block has size `≤ p + 1` and some block `A` has all its points of
    degree `p + 1`, then `b = p² + p + 1`. -/
lemma eq_v_of_block_all_deg_add_one {p : ℕ} (hp : 1 ≤ p) (D : LinearSpace (p ^ 2 + p + 1) b)
    (hmax : ∀ i : Fin b, (D.blocks i).card ≤ p + 1)
    (i₀ : Fin b) (hall : ∀ x ∈ D.blocks i₀, D.deg x = p + 1) :
    b = p ^ 2 + p + 1 := by
  let v := p ^ 2 + p + 1
  -- Extract a point on `A₀` (since `|A₀| ≥ 2`) to show `|A₀| = p + 1`.
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by have := D.card_ge_two i₀; omega : 0 < (D.blocks i₀).card)
  have hA₀_card : (D.blocks i₀).card = p + 1 :=
    card_eq_add_one_of_deg_eq hp D hmax (hall x₀ hx₀) hx₀
  -- Define the set `L` of `p² + p + 1` blocks meeting `A₀` (including `i₀`).
  let L : Finset (Fin b) := insert i₀ ((D.blocks i₀).biUnion fun x => (D.incident x).erase i₀)
  have hdisj : Set.PairwiseDisjoint (D.blocks i₀ : Set (Fin v))
      (fun x => (D.incident x).erase i₀) := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi1 hi2
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi1).1
    have hxi : x ∈ D.blocks i := (Finset.mem_filter.mp (Finset.mem_erase.mp hi1).2).2
    have hyi : y ∈ D.blocks i := (Finset.mem_filter.mp (Finset.mem_erase.mp hi2).2).2
    exact hne (D.eq_of_mem_mem hxy hxi hyi hx hy)
  have hi₀_not : i₀ ∉ (D.blocks i₀).biUnion (fun x => (D.incident x).erase i₀) := by
    simp
  have hL_card : L.card = v := by
    dsimp only [L]
    rw [Finset.card_insert_of_notMem hi₀_not, Finset.card_biUnion hdisj]
    have hterm : ∀ x ∈ D.blocks i₀, ((D.incident x).erase i₀).card = p := by
      intro x hx
      have hi₀_inc : i₀ ∈ D.incident x := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hx⟩
      rw [Finset.card_erase_of_mem hi₀_inc]
      have := hall x hx
      dsimp only [deg] at this
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hA₀_card]
    dsimp only [v]; ring
  -- Every block in `L` has size `p + 1`.
  have hL_size : ∀ i ∈ L, (D.blocks i).card = p + 1 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hmem
    · exact hA₀_card
    · rcases Finset.mem_biUnion.mp hmem with ⟨x, hx, hi'⟩
      have hxi : x ∈ D.blocks i := (Finset.mem_filter.mp (Finset.mem_erase.mp hi').2).2
      exact card_eq_add_one_of_deg_eq hp D hmax (hall x hx) hxi
  -- Sum of `|B|(|B| - 1)` over `L` already equals `v * (v - 1)`.
  have hsum_L : ∑ i ∈ L, (D.blocks i).card * ((D.blocks i).card - 1) = v * (v - 1) := by
    have hterm : ∀ i ∈ L, (D.blocks i).card * ((D.blocks i).card - 1) = (p + 1) * p := by
      intro i hi; rw [hL_size i hi]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hL_card]
    dsimp only [v]
    rw [Nat.add_sub_cancel]
    ring
  -- Therefore `L = Finset.univ` (any block outside `L` would contribute `≥ 2` to the total).
  have hL_univ : L = Finset.univ := by
    by_contra hne
    have hssub : L ⊂ Finset.univ := ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ L, hne⟩
    obtain ⟨j, _, hjL⟩ := Finset.exists_of_ssubset hssub
    have hsplit : ∑ i ∈ Finset.univ \ L, (D.blocks i).card * ((D.blocks i).card - 1) +
        ∑ i ∈ L, (D.blocks i).card * ((D.blocks i).card - 1) =
        ∑ i : Fin b, (D.blocks i).card * ((D.blocks i).card - 1) :=
      Finset.sum_sdiff (Finset.subset_univ L)
    have hj_pos : 0 < (D.blocks j).card * ((D.blocks j).card - 1) := by
      have := D.card_ge_two j
      exact Nat.mul_pos (by omega) (by omega)
    have hrem_pos : 0 < ∑ i ∈ Finset.univ \ L, (D.blocks i).card * ((D.blocks i).card - 1) := by
      have hmem : j ∈ Finset.univ \ L := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjL⟩
      have hle := Finset.single_le_sum (f := fun i => (D.blocks i).card * ((D.blocks i).card - 1))
        (fun _ _ => Nat.zero_le _) hmem
      omega
    rw [hsum_L, D.sum_card_mul_sub_one] at hsplit
    dsimp only [v] at hsplit
    omega
  change b = v
  rw [← hL_card, hL_univ, Finset.card_univ, Fintype.card_fin]

/-- **Lemma 4:** Under `v = p² + p + 1` and `b < p² + 2p + 1` (`p ≥ 1`), there exists a point
    of degree `p + 1`. -/
lemma exists_deg_eq_add_one {p : ℕ} (hp : 1 ≤ p) (D : LinearSpace (p ^ 2 + p + 1) b)
    (hmax : ∀ i : Fin b, (D.blocks i).card ≤ p + 1) (hb_lt : b < p ^ 2 + 2 * p + 1) :
    ∃ x : Fin (p ^ 2 + p + 1), D.deg x = p + 1 := by
  by_contra hnone
  push Not at hnone
  have hall_ge : ∀ x : Fin (p ^ 2 + p + 1), p + 2 ≤ D.deg x := by
    intro x
    have := deg_ge_add_one hp D hmax x
    have := hnone x
    omega
  -- First find a block `i₁` of size `p + 1`.
  have hex_long : ∃ i₁ : Fin b, (D.blocks i₁).card = p + 1 := by
    by_contra hno_long
    push Not at hno_long
    have hshort : ∀ i : Fin b, (D.blocks i).card ≤ p := fun i => by
      have := hmax i; have := hno_long i; omega
    have h1 : ∑ i : Fin b, (D.blocks i).card ≤ b * p := by
      calc ∑ i : Fin b, (D.blocks i).card ≤ ∑ _i : Fin b, p := Finset.sum_le_sum fun i _ => hshort i
        _ = b * p := by simp
    have h2 : (p ^ 2 + p + 1) * (p + 2) ≤ ∑ x : Fin (p ^ 2 + p + 1), D.deg x := by
      calc (p ^ 2 + p + 1) * (p + 2)
          = ∑ _x : Fin (p ^ 2 + p + 1), (p + 2) := by simp
        _ ≤ ∑ x : Fin (p ^ 2 + p + 1), D.deg x := Finset.sum_le_sum fun x _ => hall_ge x
    rw [D.sum_card_eq_sum_deg] at h1
    nlinarith
  obtain ⟨i₁, hi₁⟩ := hex_long
  -- Count `i₁` plus all blocks meeting `i₁` at each `x ∈ blocks i₁`: at least `1 + (p + 1)^2` blocks!
  let L : Finset (Fin b) := insert i₁ ((D.blocks i₁).biUnion fun x => (D.incident x).erase i₁)
  have hdisj : Set.PairwiseDisjoint (D.blocks i₁ : Set (Fin (p ^ 2 + p + 1)))
      (fun x => (D.incident x).erase i₁) := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi1 hi2
    have hne : i ≠ i₁ := (Finset.mem_erase.mp hi1).1
    have hxi : x ∈ D.blocks i := (Finset.mem_filter.mp (Finset.mem_erase.mp hi1).2).2
    have hyi : y ∈ D.blocks i := (Finset.mem_filter.mp (Finset.mem_erase.mp hi2).2).2
    exact hne (D.eq_of_mem_mem hxy hxi hyi hx hy)
  have hL_ge : 1 + (p + 1) * (p + 1) ≤ L.card := by
    dsimp only [L]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_biUnion hdisj]
    have hsum_ge : (p + 1) * (p + 1) ≤ ∑ x ∈ D.blocks i₁, ((D.incident x).erase i₁).card := by
      calc (p + 1) * (p + 1)
          = ∑ _x ∈ D.blocks i₁, (p + 1) := by rw [Finset.sum_const, smul_eq_mul, hi₁]
        _ ≤ ∑ x ∈ D.blocks i₁, ((D.incident x).erase i₁).card := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hi₁_inc : i₁ ∈ D.incident x := Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hx⟩
            rw [Finset.card_erase_of_mem hi₁_inc]
            have := hall_ge x
            dsimp only [deg] at this
            omega
    omega
  have hL_le : L.card ≤ b := by
    calc L.card ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = b := by rw [Finset.card_univ, Fintype.card_fin]
  nlinarith

end LinearSpace

/-! ### 4. Main Theorem (JSP-000751 / Erdős Problem #903, [EFSW85, Theorem 2]) -/

/-- **Main Theorem (JSP-000751 / Erdős Problem #903; Erdős–Fowler–Sós–Wilson [EFSW85, Theorem 2]):**
    Let `n = p² + p + 1` for any integer `p` (in particular any prime power `p`). For any
    nontrivial 2-design (pairwise balanced design / linear space) on `n` points with `b` blocks,
    if `b > n`, then `b ≥ n + p` (i.e., `b ≥ p² + 2p + 1`). -/
theorem erdos_903_efsw85_theorem2 (p b : ℕ) (D : LinearSpace (p ^ 2 + p + 1) b)
    (hb_gt : p ^ 2 + p + 1 < b) :
    p ^ 2 + 2 * p + 1 ≤ b := by
  by_contra hlt
  have hb_lt : b < p ^ 2 + 2 * p + 1 := by omega
  have hp2 : 2 ≤ p := by
    by_contra h
    have : p = 0 ∨ p = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have hp1 : 1 ≤ p := by omega
  set v := p ^ 2 + p + 1
  -- Lemmas 1, 3, 4: max block size ≤ p + 1, min degree ≥ p + 1, and some x₀ has degree p + 1.
  have hmax : ∀ i : Fin b, (D.blocks i).card ≤ p + 1 :=
    fun i => LinearSpace.card_le_add_one D hb_gt hb_lt i
  have hdeg_ge : ∀ x : Fin v, p + 1 ≤ D.deg x :=
    fun x => LinearSpace.deg_ge_add_one hp1 D hmax x
  obtain ⟨x₀, hx₀_deg⟩ := LinearSpace.exists_deg_eq_add_one hp1 D hmax hb_lt
  -- Set up the Sherman–Morrison linear maps `N`, `Nt`, `M`, `Minv`, `Q`.
  let d : Fin v → ℝ := fun x => 1 / ((D.deg x : ℝ) - 1)
  have hd_pos : ∀ x : Fin v, 0 < d x := by
    intro x
    have hx : (3 : ℝ) ≤ (D.deg x : ℝ) := by exact_mod_cast (by have := hdeg_ge x; omega : 3 ≤ D.deg x)
    have hsub : 0 < (D.deg x : ℝ) - 1 := by linarith
    dsimp only [d]; positivity
  have hd_mul : ∀ x : Fin v, ((D.deg x : ℝ) - 1) * d x = 1 := by
    intro x
    have hx : (D.deg x : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (D.deg x : ℝ) := by exact_mod_cast (by have := hdeg_ge x; omega : 3 ≤ D.deg x)
      linarith
    dsimp only [d]; field_simp [hx]
  let αS : ℝ := ∑ x : Fin v, d x
  have hαS_nonneg : 0 ≤ αS := Finset.sum_nonneg fun x _ => le_of_lt (hd_pos x)
  let σ : ℝ := 1 / (1 + αS)
  have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
  let N : (Fin b → ℝ) →ₗ[ℝ] (Fin v → ℝ) :=
    { toFun := fun u x => ∑ i ∈ D.incident x, u i
      map_add' := fun u₁ u₂ => by ext x; simp [Finset.sum_add_distrib]
      map_smul' := fun c u => by ext x; simp [Finset.mul_sum] }
  let Nt : (Fin v → ℝ) →ₗ[ℝ] (Fin b → ℝ) :=
    { toFun := fun c i => ∑ x ∈ D.blocks i, c x
      map_add' := fun c₁ c₂ => by ext i; simp [Finset.sum_add_distrib]
      map_smul' := fun r c => by ext i; simp [Finset.mul_sum] }
  let M : (Fin v → ℝ) →ₗ[ℝ] (Fin v → ℝ) :=
    { toFun := fun c x => ((D.deg x : ℝ) - 1) * c x + ∑ y : Fin v, c y
      map_add' := fun c₁ c₂ => by ext x; simp [Finset.sum_add_distrib]; ring
      map_smul' := fun r c => by
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
        ring }
  let Minv : (Fin v → ℝ) →ₗ[ℝ] (Fin v → ℝ) :=
    { toFun := fun c x => d x * c x - σ * d x * ∑ y : Fin v, d y * c y
      map_add' := fun c₁ c₂ => by
        ext x
        have hsum : ∑ y : Fin v, d y * (c₁ y + c₂ y) =
            (∑ y : Fin v, d y * c₁ y) + ∑ y : Fin v, d y * c₂ y := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        simp only [Pi.add_apply, hsum]; ring
      map_smul' := fun r c => by
        ext x
        have hsum : ∑ y : Fin v, d y * (r * c y) = r * ∑ y : Fin v, d y * c y := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hsum]; ring }
  -- Identity 1: `N (Nt c) = M c`.
  have hNNt : ∀ c : Fin v → ℝ, N (Nt c) = M c := by
    intro c
    ext x
    change ∑ i ∈ D.incident x, ∑ y ∈ D.blocks i, c y =
      ((D.deg x : ℝ) - 1) * c x + ∑ y : Fin v, c y
    have hsplit : ∀ i ∈ D.incident x,
        ∑ y ∈ D.blocks i, c y = c x + ∑ y ∈ (D.blocks i).erase x, c y := by
      intro i hi
      have hxi : x ∈ D.blocks i := (Finset.mem_filter.mp hi).2
      rw [← Finset.add_sum_erase _ _ hxi]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hbiU : ∑ i ∈ D.incident x, ∑ y ∈ (D.blocks i).erase x, c y =
        ∑ y ∈ Finset.univ.erase x, c y := by
      rw [← Finset.sum_biUnion (D.pairwiseDisjoint_erase_incident x), D.biUnion_erase_incident x]
    rw [hbiU]
    have hall_sum : c x + ∑ y ∈ Finset.univ.erase x, c y = ∑ y : Fin v, c y :=
      Finset.add_sum_erase Finset.univ c (Finset.mem_univ x)
    change (D.deg x : ℝ) * c x + ∑ y ∈ Finset.univ.erase x, c y = _
    linarith
  -- Identity 2: `M (Minv c) = c`.
  have hMMinv : ∀ c : Fin v → ℝ, M (Minv c) = c := by
    intro c
    ext x
    set S := ∑ y : Fin v, d y * c y
    change ((D.deg x : ℝ) - 1) * (d x * c x - σ * d x * S) +
      ∑ y : Fin v, (d y * c y - σ * d y * S) = c x
    have hterm1 : ((D.deg x : ℝ) - 1) * (d x * c x - σ * d x * S) = c x - σ * S := by
      have h1 : ((D.deg x : ℝ) - 1) * (d x * c x - σ * d x * S) =
          (((D.deg x : ℝ) - 1) * d x) * (c x - σ * S) := by ring
      rw [h1, hd_mul x, one_mul]
    have hterm2 : ∑ y : Fin v, (d y * c y - σ * d y * S) = σ * S := by
      rw [Finset.sum_sub_distrib]
      have hpull : ∑ y : Fin v, σ * d y * S = σ * αS * S := by
        dsimp only [αS]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hpull]
      have h1 : 1 - σ * αS = σ := by
        dsimp only [σ]
        have hpos : 1 + αS ≠ 0 := by linarith
        field_simp [hpos]
        ring
      have h2 : S - σ * αS * S = (1 - σ * αS) * S := by ring
      rw [h2, h1]
    linarith
  -- Surjectivity of `N` -> `finrank ℝ (ker N) = b - v ≤ p - 1`.
  have hN_surj : Function.Surjective N := by
    intro c
    exact ⟨Nt (Minv c), by rw [hNNt, hMMinv]⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker N) = b - v := by
    have hrn := LinearMap.finrank_range_add_finrank_ker N
    have hrange : LinearMap.range N = ⊤ := LinearMap.range_eq_top.mpr hN_surj
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    omega
  -- Define projection `Q := id - Nt ∘ Minv ∘ N`, with `range Q ⊆ ker N`.
  let Q : (Fin b → ℝ) →ₗ[ℝ] (Fin b → ℝ) := LinearMap.id - (Nt.comp (Minv.comp N))
  have hNQ : ∀ u : Fin b → ℝ, N (Q u) = 0 := by
    intro u
    change N (u - Nt (Minv (N u))) = 0
    rw [map_sub, hNNt, hMMinv, sub_self]
  -- Index the `p + 1` blocks incident to `x₀`.
  set F : Finset (Fin b) := D.incident x₀
  have hF_card : F.card = p + 1 := hx₀_deg
  let e : Fin (p + 1) ≃ {i : Fin b // i ∈ F} :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hF_card])).symm
  let blk : Fin (p + 1) → Fin b := fun k => (e k).1
  have hblk_mem : ∀ k : Fin (p + 1), blk k ∈ F := fun k => (e k).2
  have hblk_inj : Function.Injective blk := fun k₁ k₂ h => e.injective (Subtype.ext h)
  -- Embed `Fin p → ℝ` injectively into the zero-sum subspace supported on `F`.
  let embed : (Fin p → ℝ) →ₗ[ℝ] (Fin b → ℝ) :=
    { toFun := fun w i =>
        if h : i ∈ F then
          let k := e.symm ⟨i, h⟩
          if hk : k.val < p then w ⟨k.val, hk⟩ else -∑ j : Fin p, w j
        else 0
      map_add' := fun w₁ w₂ => by
        ext i
        by_cases h : i ∈ F
        · simp only [h, ↓reduceDIte, Pi.add_apply]
          split_ifs
          · rfl
          · simp [Finset.sum_add_distrib]; ring
        · simp [h]
      map_smul' := fun r w => by
        ext i
        by_cases h : i ∈ F
        · simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs
          · rfl
          · simp [Finset.mul_sum]
        · simp [h] }
  have hembed_eval : ∀ (w : Fin p → ℝ) (j : Fin p),
      embed w (blk ⟨j.val, by omega⟩) = w j := by
    intro w j
    change (if h : blk ⟨j.val, by omega⟩ ∈ F then _ else 0) = w j
    simp only [hblk_mem ⟨j.val, by omega⟩, ↓reduceDIte]
    have heq : e.symm ⟨blk ⟨j.val, by omega⟩, hblk_mem ⟨j.val, by omega⟩⟩ = ⟨j.val, by omega⟩ :=
      e.symm_apply_apply ⟨j.val, by omega⟩
    simp only [heq, j.isLt, ↓reduceDIte, Fin.eta]
  have hembed_last : ∀ (w : Fin p → ℝ),
      embed w (blk ⟨p, by omega⟩) = -∑ j : Fin p, w j := by
    intro w
    change (if h : blk ⟨p, by omega⟩ ∈ F then _ else 0) = -∑ j : Fin p, w j
    simp only [hblk_mem ⟨p, by omega⟩, ↓reduceDIte]
    have heq : e.symm ⟨blk ⟨p, by omega⟩, hblk_mem ⟨p, by omega⟩⟩ = ⟨p, by omega⟩ :=
      e.symm_apply_apply ⟨p, by omega⟩
    simp only [heq, lt_irrefl, ↓reduceDIte]
  have hembed_inj : Function.Injective embed := by
    intro w₁ w₂ hEq
    ext j
    have h := congrFun hEq (blk ⟨j.val, by omega⟩)
    rwa [hembed_eval, hembed_eval] at h
  have hembed_supp : ∀ (w : Fin p → ℝ) (i : Fin b), i ∉ F → embed w i = 0 := by
    intro w i hi
    change (if h : i ∈ F then _ else 0) = 0
    simp only [hi, ↓reduceDIte]
  have hembed_sum : ∀ (w : Fin p → ℝ), ∑ i ∈ F, embed w i = 0 := by
    intro w
    have hF_img : F = Finset.univ.image blk := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hi
        refine ⟨e.symm ⟨i, hi⟩, ?_⟩
        dsimp only [blk]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
      · rintro ⟨k, rfl⟩; exact hblk_mem k
    rw [hF_img, Finset.sum_image (fun k₁ _ k₂ _ h => hblk_inj h), Fin.sum_univ_castSucc]
    have hinit : ∑ j : Fin p, embed w (blk j.castSucc) = ∑ j : Fin p, w j := by
      refine Finset.sum_congr rfl fun j _ => hembed_eval w j
    rw [hinit, Fin.last, hembed_last]
    ring
  -- Map `Fin p → ℝ` into `ker N` via `Q ∘ embed`; by dimension comparison (`p > b - v`), `ker ≠ ⊥`.
  let Ψ : (Fin p → ℝ) →ₗ[ℝ] LinearMap.ker N :=
    LinearMap.codRestrict (LinearMap.ker N) (Q.comp embed) (fun w => hNQ (embed w))
  have hΨ_not_inj : ¬ Function.Injective Ψ := by
    intro hinj
    have hle : Module.finrank ℝ (Fin p → ℝ) ≤ Module.finrank ℝ (LinearMap.ker N) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, hker_dim] at hle
    omega
  have hex_w : ∃ w : Fin p → ℝ, w ≠ 0 ∧ Ψ w = 0 := by
    by_contra hnone
    push Not at hnone
    apply hΨ_not_inj
    intro w₁ w₂ hEq
    by_contra hne
    have hsub : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr hne
    have h0 : Ψ (w₁ - w₂) = 0 := by rw [map_sub, hEq, sub_self]
    exact hnone (w₁ - w₂) hsub h0
  obtain ⟨w, hw_ne, hΨw⟩ := hex_w
  set u : Fin b → ℝ := embed w
  have hu_ne : u ≠ 0 := fun h => hw_ne (hembed_inj (by rw [map_zero]; exact h))
  have hu_supp : ∀ i : Fin b, i ∉ F → u i = 0 := hembed_supp w
  have hu_sum : ∑ i ∈ F, u i = 0 := hembed_sum w
  have hQu : Q u = 0 := congrArg Subtype.val hΨw
  -- Compute `(Q u) i` explicitly for every `i ∈ F` and evaluate `∑_{i ∈ F} u i * (Q u) i = 0`.
  let α : Fin b → ℝ := fun i => ∑ x ∈ D.blocks i, d x
  let β : Fin b → ℝ := fun i => 1 - ∑ x ∈ (D.blocks i).erase x₀, d x
  have hNu_x0 : N u x₀ = 0 := by
    change ∑ i ∈ F, u i = 0
    exact hu_sum
  have hNu_other : ∀ i ∈ F, ∀ x ∈ (D.blocks i).erase x₀, N u x = u i := by
    intro i hi x hx
    have hx_ne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
    have hxi : x ∈ D.blocks i := (Finset.mem_erase.mp hx).2
    have hx0i : x₀ ∈ D.blocks i := (Finset.mem_filter.mp hi).2
    change ∑ j ∈ D.incident x, u j = u i
    rw [Finset.sum_eq_single i]
    · intro j hj hji
      by_cases hjF : j ∈ F
      · exfalso
        have hxj : x ∈ D.blocks j := (Finset.mem_filter.mp hj).2
        have hx0j : x₀ ∈ D.blocks j := (Finset.mem_filter.mp hjF).2
        exact hji (D.eq_of_mem_mem hx_ne hxj hx0j hxi hx0i)
      · exact hu_supp j hjF
    · intro hi_not
      exfalso
      exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)
  -- Compute `S_u := ∑ y, d y * (N u) y = ∑_{j ∈ F} α j * u j`.
  have hSu_eq : ∑ y : Fin v, d y * N u y = ∑ j ∈ F, α j * u j := by
    have h1 : ∑ y : Fin v, d y * N u y = d x₀ * N u x₀ + ∑ y ∈ Finset.univ.erase x₀, d y * N u y :=
      (Finset.add_sum_erase Finset.univ (fun y => d y * N u y) (Finset.mem_univ x₀)).symm
    rw [h1, hNu_x0, mul_zero, zero_add, ← D.biUnion_erase_incident x₀,
      Finset.sum_biUnion (D.pairwiseDisjoint_erase_incident x₀)]
    have h2 : ∑ j ∈ F, ∑ y ∈ (D.blocks j).erase x₀, d y * N u y =
        ∑ j ∈ F, (α j - d x₀) * u j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hinner : ∑ y ∈ (D.blocks j).erase x₀, d y * N u y =
          (∑ y ∈ (D.blocks j).erase x₀, d y) * u j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy => by rw [hNu_other j hj y hy]
      rw [hinner]
      have hx0j : x₀ ∈ D.blocks j := (Finset.mem_filter.mp hj).2
      have hα_split : d x₀ + ∑ y ∈ (D.blocks j).erase x₀, d y = α j :=
        Finset.add_sum_erase (D.blocks j) d hx0j
      rw [← hα_split]
      ring
    rw [h2]
    have h3 : ∑ j ∈ F, (α j - d x₀) * u j =
        (∑ j ∈ F, α j * u j) - d x₀ * ∑ j ∈ F, u j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h3, hu_sum, mul_zero, sub_zero]
  -- Explicit formula `(Q u) i = β i * u i + σ * α i * (∑_{j ∈ F} α j * u j)` for `i ∈ F`.
  set Su : ℝ := ∑ j ∈ F, α j * u j
  have hQu_eval : ∀ i ∈ F, Q u i = β i * u i + σ * α i * Su := by
    intro i hi
    have hx0i : x₀ ∈ D.blocks i := (Finset.mem_filter.mp hi).2
    change u i - ∑ y ∈ D.blocks i, (d y * N u y - σ * d y * ∑ z : Fin v, d z * N u z) = _
    rw [hSu_eq, Finset.sum_sub_distrib]
    have hpart1 : ∑ y ∈ D.blocks i, d y * N u y = (1 - β i) * u i := by
      rw [← Finset.add_sum_erase (D.blocks i) (fun y => d y * N u y) hx0i, hNu_x0, mul_zero, zero_add]
      have hinner : ∑ y ∈ (D.blocks i).erase x₀, d y * N u y =
          (∑ y ∈ (D.blocks i).erase x₀, d y) * u i := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy => by rw [hNu_other i hi y hy]
      rw [hinner]
      dsimp only [β]
      ring
    have hpart2 : ∑ y ∈ D.blocks i, σ * d y * Su = σ * α i * Su := by
      dsimp only [α]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hpart1, hpart2]
    ring
  -- Nonnegativity `β i ≥ 0` for all `i ∈ F`.
  have hβ_nonneg : ∀ i ∈ F, 0 ≤ β i := by
    intro i hi
    have hx0i : x₀ ∈ D.blocks i := (Finset.mem_filter.mp hi).2
    dsimp only [β]
    have hsum_le : ∑ x ∈ (D.blocks i).erase x₀, d x ≤ 1 := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      calc ∑ x ∈ (D.blocks i).erase x₀, d x
          ≤ ∑ _x ∈ (D.blocks i).erase x₀, (1 / (p : ℝ)) := by
            refine Finset.sum_le_sum fun x _ => ?_
            dsimp only [d]
            have hge : (p : ℝ) ≤ (D.deg x : ℝ) - 1 := by
              have : p + 1 ≤ D.deg x := hdeg_ge x
              have : (p : ℝ) + 1 ≤ (D.deg x : ℝ) := by exact_mod_cast this
              linarith
            exact one_div_le_one_div_of_le hp_pos hge
        _ = (((D.blocks i).erase x₀).card : ℝ) * (1 / (p : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (p : ℝ) * (1 / (p : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [Finset.card_erase_of_mem hx0i]
            have : (D.blocks i).card - 1 ≤ p := by have := hmax i; omega
            exact_mod_cast this
        _ = 1 := by field_simp [ne_of_gt hp_pos]
    linarith
  -- Dot product: `0 = ∑_{i ∈ F} β i * (u i)^2 + σ * Su^2`.
  have hquad : (∑ i ∈ F, β i * (u i) ^ 2) + σ * Su ^ 2 = 0 := by
    have h0 : ∑ i ∈ F, u i * Q u i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hQu]; simp
    have h1 : ∑ i ∈ F, u i * Q u i = (∑ i ∈ F, β i * (u i) ^ 2) + σ * Su ^ 2 := by
      have hterm : ∀ i ∈ F, u i * Q u i = β i * (u i) ^ 2 + (σ * Su) * (α i * u i) := by
        intro i hi; rw [hQu_eval i hi]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    linarith
  -- Extract `i* ∈ F` with `u i* ≠ 0`, hence `β i* = 0`.
  have hex_i : ∃ i ∈ F, u i ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hu_ne
    ext i
    by_cases hi : i ∈ F
    · exact hnone i hi
    · exact hu_supp i hi
  obtain ⟨iStar, hiStar_F, huStar_ne⟩ := hex_i
  have hβ_sum_zero : ∑ i ∈ F, β i * (u i) ^ 2 = 0 := by
    have h1 : 0 ≤ ∑ i ∈ F, β i * (u i) ^ 2 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hβ_nonneg i hi) (sq_nonneg _)
    have h2 : 0 ≤ σ * Su ^ 2 := mul_nonneg (le_of_lt hσ_pos) (sq_nonneg _)
    linarith
  have hβStar_mul : β iStar * (u iStar) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
      mul_nonneg (hβ_nonneg i hi) (sq_nonneg _)).mp hβ_sum_zero iStar hiStar_F
  have hβStar_zero : β iStar = 0 :=
    (mul_eq_zero.mp hβStar_mul).resolve_right (pow_ne_zero 2 huStar_ne)
  -- `β iStar = 0` forces every point `x ∈ blocks iStar` to have `deg x = p + 1`!
  have hall_deg : ∀ x ∈ D.blocks iStar, D.deg x = p + 1 := by
    intro x hx
    by_cases hxx0 : x = x₀
    · rw [hxx0]; exact hx₀_deg
    · have hx_er : x ∈ (D.blocks iStar).erase x₀ := Finset.mem_erase.mpr ⟨hxx0, hx⟩
      have hx0_in : x₀ ∈ D.blocks iStar := (Finset.mem_filter.mp hiStar_F).2
      by_contra hne
      have hgt : p + 1 < D.deg x := by have := hdeg_ge x; omega
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have hd_lt : d x < 1 / (p : ℝ) := by
        dsimp only [d]
        apply one_div_lt_one_div_of_lt hp_pos
        have : (p : ℝ) + 2 ≤ (D.deg x : ℝ) := by exact_mod_cast (by omega : p + 2 ≤ D.deg x)
        linarith
      have hsum_lt : ∑ y ∈ (D.blocks iStar).erase x₀, d y < 1 := by
        calc ∑ y ∈ (D.blocks iStar).erase x₀, d y
            < ∑ _y ∈ (D.blocks iStar).erase x₀, (1 / (p : ℝ)) := by
              refine Finset.sum_lt_sum (fun y _ => ?_) ⟨x, hx_er, hd_lt⟩
              dsimp only [d]
              have hge : (p : ℝ) ≤ (D.deg y : ℝ) - 1 := by
                have : (p : ℝ) + 1 ≤ (D.deg y : ℝ) := by exact_mod_cast hdeg_ge y
                linarith
              exact one_div_le_one_div_of_le hp_pos hge
          _ = (((D.blocks iStar).erase x₀).card : ℝ) * (1 / (p : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (p : ℝ) * (1 / (p : ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              rw [Finset.card_erase_of_mem hx0_in]
              have : (D.blocks iStar).card - 1 ≤ p := by have := hmax iStar; omega
              exact_mod_cast this
          _ = 1 := by field_simp [ne_of_gt hp_pos]
      dsimp only [β] at hβStar_zero
      linarith
  -- Lemma 2 yields `b = p² + p + 1`, contradicting `b > p² + p + 1`!
  have hb_eq : b = p ^ 2 + p + 1 :=
    LinearSpace.eq_v_of_block_all_deg_add_one hp1 D hmax iStar hall_deg
  omega

/-- **Corollary (Original Erdős–Sós Formulation for Prime Powers, JSP-000751 / Erdős #903):**
    For any prime power `p` and `n = p² + p + 1`, if a nontrivial 2-design on `n` points has
    `t > n` blocks, then `t ≥ n + p`. -/
theorem erdos_903_prime_power (p t : ℕ) (_hp : IsPrimePow p)
    (D : LinearSpace (p ^ 2 + p + 1) t) (ht : p ^ 2 + p + 1 < t) :
    (p ^ 2 + p + 1) + p ≤ t := by
  have h := erdos_903_efsw85_theorem2 p t D ht
  omega

end JSP000751
