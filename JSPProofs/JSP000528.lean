import JSPProofs.JSP000888
import JSPProofs.JSP000528_RotSys
import JSPProofs.JSP000528_Uncross
import JSPProofs.JSP000528_Poly
import JSPProofs.JSP000528_Circ

/-!
# JSP-000528 — Erdős Problem #652: Bipartite Distinct Distances & Few-Distance Points in ℝ²

This module completes the formalization of **Erdős Problem #652** (Mathialagan 2021,
*On Bipartite Distinct Distances in the Plane*, arXiv:1912.01883, combined with Elekes's
circle-grid construction):

- **Part 3:** Perpendicular bisectors (`perpBisector`), the 2-arcs-per-circle IVT bound
  (`circle2_bisector_arcs_le_two`), the dyadic rich-bisector multiplicity bound
  (`bisector_bound` via `JSP000888.rich_lines_bound`), and **`mathialagan_bipartite_distances`**
  (proved in the stronger per-point form `∃ p ∈ P, c √(|P||Q|) ≤ distCountFrom p Q`).
- **Part 4:** **`elekes_circle_grid`** (matching `O(√(mn))` upper bound) and **`erdos_652`**
  (full resolution of Erdős Problem #652: `α_k = Θ(√k) → ∞`).
-/

namespace JSP000528

open scoped BigOperators
open JSP000888

/-! ## Distance Counts -/

/-- Number of distinct Euclidean distances from `p` to `Q` (equivalently distinct squared distances). -/
noncomputable def distCountFrom (p : P2) (Q : Finset P2) : ℕ :=
  (@Finset.image P2 ℝ (Classical.decEq ℝ) (fun q => Real.sqrt (distSq2 p q)) Q).card

/-- Number of distinct Euclidean distances between `P` and `Q`. -/
noncomputable def bipartiteDistCount (P Q : Finset P2) : ℕ :=
  (@Finset.image (P2 × P2) ℝ (Classical.decEq ℝ) (fun pq => Real.sqrt (distSq2 pq.1 pq.2)) (P ×ˢ Q)).card

lemma distCountFrom_eq_distSq (p : P2) (Q : Finset P2) :
    distCountFrom p Q = (@Finset.image P2 ℝ (Classical.decEq ℝ) (fun q => distSq2 p q) Q).card := by
  classical
  unfold distCountFrom
  rw [show Q.image (fun q => Real.sqrt (distSq2 p q)) = (Q.image (fun q => distSq2 p q)).image Real.sqrt by
    rw [Finset.image_image]; rfl]
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨q₁, _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨q₂, _, rfl⟩
  exact (Real.sqrt_inj (distSq2_nonneg _ _) (distSq2_nonneg _ _)).mp hxy

lemma bipartiteDistCount_eq_distSq (P Q : Finset P2) :
    bipartiteDistCount P Q =
      (@Finset.image (P2 × P2) ℝ (Classical.decEq ℝ) (fun pq => distSq2 pq.1 pq.2) (P ×ˢ Q)).card := by
  classical
  unfold bipartiteDistCount
  rw [show (P ×ˢ Q).image (fun pq => Real.sqrt (distSq2 pq.1 pq.2)) =
      ((P ×ˢ Q).image (fun pq => distSq2 pq.1 pq.2)).image Real.sqrt by
    rw [Finset.image_image]; rfl]
  refine Finset.card_image_of_injOn ?_
  intro x hx y hy hxy
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨pq₁, _, rfl⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨pq₂, _, rfl⟩
  exact (Real.sqrt_inj (distSq2_nonneg _ _) (distSq2_nonneg _ _)).mp hxy

lemma distCountFrom_le_bipartiteDistCount {p : P2} {P Q : Finset P2} (hp : p ∈ P) :
    distCountFrom p Q ≤ bipartiteDistCount P Q := by
  classical
  rw [distCountFrom_eq_distSq, bipartiteDistCount_eq_distSq]
  refine Finset.card_le_card ?_
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨q, hq, rfl⟩
  exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

lemma distCountFrom_mono {p : P2} {Q₁ Q₂ : Finset P2} (hsub : Q₁ ⊆ Q₂) :
    distCountFrom p Q₁ ≤ distCountFrom p Q₂ := by
  classical
  rw [distCountFrom_eq_distSq, distCountFrom_eq_distSq]
  exact Finset.card_le_card (Finset.image_subset_image hsub)

lemma distCountFrom_union_le (p : P2) (A B : Finset P2) :
    distCountFrom p (A ∪ B) ≤ distCountFrom p A + distCountFrom p B := by
  classical
  rw [distCountFrom_eq_distSq, distCountFrom_eq_distSq, distCountFrom_eq_distSq, Finset.image_union]
  exact Finset.card_union_le _ _

lemma distCountFrom_le_card (p : P2) (Q : Finset P2) : distCountFrom p Q ≤ Q.card := by
  classical
  rw [distCountFrom_eq_distSq]
  exact Finset.card_image_le

/-! ## Part 3: Perpendicular Bisectors & Mathialagan's Bipartite Distinct Distances Theorem -/

/-- Perpendicular bisector of two points `u, v ∈ ℝ²`. -/
def perpBisector (u v : P2) : Set P2 :=
  {p : P2 | distSq2 p u = distSq2 p v}

lemma perpBisector_symm (u v : P2) : perpBisector u v = perpBisector v u := by
  ext p; simp [perpBisector, eq_comm]

lemma perpBisector_isAffineLine {u v : P2} (hne : u ≠ v) : IsAffineLine (perpBisector u v) := by
  refine ⟨2 * (v.1 - u.1), 2 * (v.2 - u.2), u.1 ^ 2 + u.2 ^ 2 - v.1 ^ 2 - v.2 ^ 2, ?_, ?_⟩
  · by_contra h; push Not at h
    exact hne (Prod.ext (by linarith) (by linarith))
  · ext p
    change distSq2 p u = distSq2 p v ↔
      2 * (v.1 - u.1) * p.1 + 2 * (v.2 - u.2) * p.2 + (u.1 ^ 2 + u.2 ^ 2 - v.1 ^ 2 - v.2 ^ 2) = 0
    unfold distSq2 normSq2 sub2; dsimp only
    constructor <;> intro h <;> linarith

/-- **Two-Arcs-Per-Circle Bisector Bound:**
On any circle `C` and any affine line `ℓ`, among a finite family of pairwise open-disjoint
circular arcs `(θ1 i, θ2 i)` (`0 < θ2 i - θ1 i < 2π`) whose endpoints have perpendicular bisector `ℓ`,
there are at most `2` arcs. -/
lemma circle2_bisector_arcs_le_two {ι : Type*} (C : Circle2) {ℓ : Set P2} (hℓ : IsAffineLine ℓ)
    (I : Finset ι) (θ1 θ2 : ι → ℝ)
    (h1 : ∀ i ∈ I, θ1 i < θ2 i)
    (h2 : ∀ i ∈ I, θ2 i - θ1 i < 2 * Real.pi)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (openArc C (θ1 i) (θ2 i)) (openArc C (θ1 j) (θ2 j)))
    (hbis : ∀ i ∈ I, perpBisector (C.pt (θ1 i)) (C.pt (θ2 i)) = ℓ) :
    I.card ≤ 2 := by
  classical
  rcases hℓ with ⟨a, b, c, hab, hℓ_eq⟩
  let f : P2 → ℝ := fun p => a * p.1 + b * p.2 + c
  -- For each `i ∈ I`, `f (C.pt (θ1 i))` and `f (C.pt (θ2 i))` have opposite strict signs, so IVT gives `θ_i ∈ (θ1 i, θ2 i)` with `C.pt θ_i ∈ ℓ`!
  have hivt : ∀ i ∈ I, ∃ θ : ℝ, θ1 i < θ ∧ θ < θ2 i ∧ C.pt θ ∈ ℓ := by
    intro i hi
    let u := C.pt (θ1 i)
    let v := C.pt (θ2 i)
    have huv : u ≠ v := C.pt_ne_of_lt_two_pi (h1 i hi) (h2 i hi)
    have hmid : ((u.1 + v.1) / 2, (u.2 + v.2) / 2) ∈ ℓ := by
      rw [← hbis i hi]
      change distSq2 ((u.1 + v.1) / 2, (u.2 + v.2) / 2) u = distSq2 ((u.1 + v.1) / 2, (u.2 + v.2) / 2) v
      unfold distSq2 normSq2 sub2; ring
    have hmid0 : f ((u.1 + v.1) / 2, (u.2 + v.2) / 2) = 0 := by rw [hℓ_eq] at hmid; exact hmid
    have hsum0 : f u + f v = 0 := by unfold f at hmid0 ⊢; linarith
    have hfu_ne : f u ≠ 0 := by
      intro h0
      have huℓ : u ∈ ℓ := by rw [hℓ_eq]; exact h0
      rw [← hbis i hi] at huℓ
      change distSq2 u u = distSq2 u v at huℓ
      rw [show distSq2 u u = 0 by unfold distSq2 normSq2 sub2; ring] at huℓ
      exact huv (distSq2_eq_zero.mp huℓ.symm)
    have hcont : Continuous (fun θ : ℝ => f (C.pt θ)) := by
      have hc := C.continuous_pt
      unfold f; fun_prop
    rcases lt_or_gt_of_ne hfu_ne with hneg | hpos
    · have hfv_pos : 0 < f v := by linarith
      have h0mem : (0 : ℝ) ∈ Set.Ioo (f (C.pt (θ1 i))) (f (C.pt (θ2 i))) := ⟨hneg, hfv_pos⟩
      obtain ⟨θ, hθ_mem, hθ0⟩ := intermediate_value_Ioo (le_of_lt (h1 i hi)) hcont.continuousOn h0mem
      exact ⟨θ, hθ_mem.1, hθ_mem.2, by rw [hℓ_eq]; exact hθ0⟩
    · have hfv_neg : f v < 0 := by linarith
      have h0mem : (0 : ℝ) ∈ Set.Ioo (f (C.pt (θ2 i))) (f (C.pt (θ1 i))) := ⟨hfv_neg, hpos⟩
      obtain ⟨θ, hθ_mem, hθ0⟩ := intermediate_value_Ioo' (le_of_lt (h1 i hi)) hcont.continuousOn h0mem
      exact ⟨θ, hθ_mem.1, hθ_mem.2, by rw [hℓ_eq]; exact hθ0⟩
  obtain ⟨q₁, q₂, hq⟩ := circle2_inter_line_le_two C ⟨a, b, c, hab, hℓ_eq⟩
  let pickPt : ι → P2 := fun i => if hi : i ∈ I then C.pt (hivt i hi).choose else q₁
  have hle : I.card ≤ ({q₁, q₂} : Finset P2).card := by
    refine Finset.card_le_card_of_injOn pickPt ?_ ?_
    · intro i hi
      have hi' : i ∈ I := Finset.mem_coe.mp hi
      rw [Finset.mem_coe]
      unfold pickPt; simp only [hi', ↓reduceDIte]
      have hsp := (hivt i hi').choose_spec
      rcases hq _ (C.pt_mem _) hsp.2.2 with h | h <;> simp [h]
    · intro i hi j hj heq
      have hi' : i ∈ I := Finset.mem_coe.mp hi
      have hj' : j ∈ I := Finset.mem_coe.mp hj
      by_contra hne
      unfold pickPt at heq; simp only [hi', hj', ↓reduceDIte] at heq
      have hsi := (hivt i hi').choose_spec
      have hsj := (hivt j hj').choose_spec
      exact Set.disjoint_left.mp (hdisj i hi' j hj' hne)
        ⟨_, hsi.1, hsi.2.1, rfl⟩ ⟨_, hsj.1, hsj.2.1, heq⟩
  exact hle.trans Finset.card_le_two

/-- Elementary geometric sum bound: `∑ i ∈ Icc 1 K, (1 / 4 : ℝ) ^ i ≤ 1 / 3`. -/
lemma sum_inv_four_pow_le (K : ℕ) :
    ∑ i ∈ Finset.Icc 1 K, ((1 : ℝ) / 4) ^ i ≤ 1 / 3 := by
  have haux : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, ((1 : ℝ) / 4) ^ i = (1 - ((1 : ℝ) / 4) ^ n) / 3 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      rw [pow_succ]; ring
  rw [haux K]
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 4) ^ K := by positivity
  linarith

open Classical in
/-- Canonical angle `θ ∈ [0, 2π)` for a point on `C`. -/
noncomputable def circleCanonAngle (C : Circle2) (q : P2) : ℝ :=
  if h : C.mem q then (C.exists_angle h).choose else 0

lemma circleCanonAngle_spec (C : Circle2) {q : P2} (hq : C.mem q) :
    0 ≤ circleCanonAngle C q ∧ circleCanonAngle C q < 2 * Real.pi ∧ C.pt (circleCanonAngle C q) = q := by
  unfold circleCanonAngle; simp only [hq, ↓reduceDIte]
  exact (C.exists_angle hq).choose_spec

lemma circleCanonAngle_injOn (C : Circle2) : Set.InjOn (circleCanonAngle C) {q | C.mem q} := by
  intro q₁ h1 q₂ h2 heq
  rw [← (circleCanonAngle_spec C h1).2.2, ← (circleCanonAngle_spec C h2).2.2, heq]

open Classical in
/-- Given a circle `C` with `k ≥ 3` points of `Q` on it, construct `k` consecutive open-disjoint
circular arcs on `C` with pairwise distinct unordered endpoint pairs in `Sym2 Q`, no point of `Q`
in any open arc, and each arc spanning `< 2π`. -/
lemma circle_consecutive_arcs (Q : Finset P2) (C : Circle2)
    (hcard3 : 3 ≤ (Q.filter C.mem).card) :
    ∃ (E_C : Finset (Sym2 Q)) (a_C b_C : Sym2 Q → ℝ),
      E_C.card = (Q.filter C.mem).card ∧
      (∀ e ∈ E_C, ¬ e.IsDiag) ∧
      (∀ e ∈ E_C, a_C e < b_C e ∧ b_C e - a_C e < 2 * Real.pi) ∧
      (∀ e ∈ E_C, ∃ u v : Q, e = s(u, v) ∧ C.pt (a_C e) = u.1 ∧ C.pt (b_C e) = v.1) ∧
      (∀ e ∈ E_C, ∀ q ∈ Q, q ∉ openArc C (a_C e) (b_C e)) ∧
      (∀ e₁ ∈ E_C, ∀ e₂ ∈ E_C, e₁ ≠ e₂ → Disjoint (openArc C (a_C e₁) (b_C e₁)) (openArc C (a_C e₂) (b_C e₂))) := by
  classical
  let S := Q.filter C.mem
  let angSet : Finset ℝ := S.image (circleCanonAngle C)
  let L : List ℝ := angSet.sort (· ≤ ·)
  have hS_inj : Set.InjOn (circleCanonAngle C) S := fun q₁ h1 q₂ h2 =>
    circleCanonAngle_injOn C (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
  have hL_len : L.length = S.card := by
    rw [Finset.length_sort, Finset.card_image_of_injOn hS_inj]
  have hL_ge3 : 3 ≤ L.length := hL_len ▸ hcard3
  have hL_strict : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i]'hi < L[j]'hj := by
    intro i j hi hj hij
    have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort angSet (· ≤ ·)) i j hi hj hij
    have hne := List.pairwise_iff_getElem.mp (Finset.sort_nodup angSet (· ≤ ·)) i j hi hj hij
    exact lt_of_le_of_ne hle hne
  have hL_pt : ∀ i (hi : i < L.length), C.pt (L[i]'hi) ∈ S ∧ 0 ≤ L[i]'hi ∧ L[i]'hi < 2 * Real.pi := by
    intro i hi
    have hm : L[i]'hi ∈ angSet := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    rcases Finset.mem_image.mp hm with ⟨q, hq, heq⟩
    have hsp := circleCanonAngle_spec C (Finset.mem_filter.mp hq).2
    rw [← heq, hsp.2.2]
    exact ⟨hq, hsp.1, hsp.2.1⟩
  let ptAt (i : Fin L.length) : Q := ⟨C.pt (L[i.1]'i.2), (Finset.mem_filter.mp (hL_pt i.1 i.2).1).1⟩
  let nextIdx (i : Fin L.length) : Fin L.length := ⟨(i.1 + 1) % L.length, Nat.mod_lt _ (by omega)⟩
  let aOf (i : Fin L.length) : ℝ := L[i.1]'i.2
  let bOf (i : Fin L.length) : ℝ :=
    if h : i.1 + 1 < L.length then L[i.1 + 1]'h else L[0]'(by omega) + 2 * Real.pi
  let edgeOf (i : Fin L.length) : Sym2 Q := s(ptAt i, ptAt (nextIdx i))
  have hpt_inj : Function.Injective ptAt := by
    intro i j hij
    have hval : C.pt (L[i.1]'i.2) = C.pt (L[j.1]'j.2) := congrArg Subtype.val hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact C.pt_ne_of_lt_two_pi (hL_strict i.1 j.1 i.2 j.2 hlt)
        (by linarith [(hL_pt i.1 i.2).2.1, (hL_pt j.1 j.2).2.2]) hval
    · exact C.pt_ne_of_lt_two_pi (hL_strict j.1 i.1 j.2 i.2 hgt)
        (by linarith [(hL_pt j.1 j.2).2.1, (hL_pt i.1 i.2).2.2]) hval.symm
  have hedge_inj : Function.Injective edgeOf := by
    intro i j hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hpt_inj h1
    · exfalso
      have hi1 : i = nextIdx j := hpt_inj h1
      have hj1 : j = nextIdx i := hpt_inj h2.symm
      have hvi : i.1 = (j.1 + 1) % L.length := congrArg Fin.val hi1
      have hvj : j.1 = (i.1 + 1) % L.length := congrArg Fin.val hj1
      have hi_lt := i.2; have hj_lt := j.2
      by_cases h1' : j.1 + 1 < L.length <;> by_cases h2' : i.1 + 1 < L.length
      · rw [Nat.mod_eq_of_lt h1'] at hvi; rw [Nat.mod_eq_of_lt h2'] at hvj; omega
      · rw [Nat.mod_eq_of_lt h1'] at hvi
        have : i.1 + 1 = L.length := by omega
        rw [this, Nat.mod_self] at hvj; omega
      · rw [Nat.mod_eq_of_lt h2'] at hvj
        have : j.1 + 1 = L.length := by omega
        rw [this, Nat.mod_self] at hvi; omega
      · have : j.1 + 1 = L.length := by omega
        rw [this, Nat.mod_self] at hvi; omega
  have hba : ∀ i : Fin L.length, aOf i < bOf i ∧ bOf i - aOf i < 2 * Real.pi := by
    intro i
    dsimp only [aOf, bOf]
    split_ifs with h
    · exact ⟨hL_strict i.1 (i.1 + 1) i.2 h (by omega),
        by linarith [(hL_pt i.1 i.2).2.1, (hL_pt (i.1 + 1) h).2.2]⟩
    · have hi_ge1 : 0 < i.1 := by omega
      have h0_lt := hL_strict 0 i.1 (by omega) i.2 hi_ge1
      exact ⟨by linarith [(hL_pt i.1 i.2).2.2, (hL_pt 0 (by omega)).2.1], by linarith⟩
  have hb_pt : ∀ i : Fin L.length, C.pt (bOf i) = (ptAt (nextIdx i)).1 := by
    intro i
    dsimp only [bOf, ptAt, nextIdx]
    split_ifs with h
    · simp only [Nat.mod_eq_of_lt h]
    · have heq : i.1 + 1 = L.length := by omega
      simp only [heq, Nat.mod_self, C.pt_add_two_pi]
  -- Helper: canonical angle of any point in `openArc C (aOf i) (bOf i)` is uniquely determined by `i`!
  have hnoQ_i : ∀ i : Fin L.length, ∀ q ∈ Q, q ∉ openArc C (aOf i) (bOf i) := by
    rintro i q hq ⟨θ, h1, h2, rfl⟩
    have hqS : C.pt θ ∈ S := Finset.mem_filter.mpr ⟨hq, C.pt_mem θ⟩
    have hmem_L : circleCanonAngle C (C.pt θ) ∈ L :=
      (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨C.pt θ, hqS, rfl⟩)
    obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hmem_L
    have hsp := circleCanonAngle_spec C (C.pt_mem θ)
    -- Either `θ ∈ [0, 2π)` (so `θ = L[m]`) or `θ ∈ [2π, 4π)` (so `θ - 2π = L[m]`)!
    have hθ_eq : θ = L[m]'hm ∨ θ - 2 * Real.pi = L[m]'hm := by
      by_cases hlt2 : θ < 2 * Real.pi
      · left
        have hnn : 0 ≤ θ := le_trans (hL_pt i.1 i.2).2.1 (le_of_lt h1)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact C.pt_ne_of_lt_two_pi hlt (by linarith [hsp.1, hsp.2.1, hget]) (hget ▸ hsp.2.2).symm
        · exact C.pt_ne_of_lt_two_pi hgt (by linarith [hsp.1, hsp.2.1, hget]) (hget ▸ hsp.2.2)
      · right
        push Not at hlt2
        have hlt4 : θ < 4 * Real.pi := by
          have := (hba i).2; linarith [(hL_pt i.1 i.2).2.2]
        have hpt2 : C.pt (θ - 2 * Real.pi) = C.pt θ := by
          have := C.pt_add_two_pi (θ - 2 * Real.pi)
          have heq' : θ - 2 * Real.pi + 2 * Real.pi = θ := by ring
          rw [heq'] at this; exact this.symm
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact C.pt_ne_of_lt_two_pi hlt (by linarith [hsp.1, hsp.2.1, hget]) (hpt2.trans (hget ▸ hsp.2.2).symm)
        · exact C.pt_ne_of_lt_two_pi hgt (by linarith [hsp.1, hsp.2.1, hget]) ((hget ▸ hsp.2.2).trans hpt2.symm)
    dsimp only [aOf, bOf] at h1 h2
    split_ifs at h2 with hi
    · rcases hθ_eq with rfl | h2pi
      · rcases lt_or_ge m (i.1 + 1) with hlt | hge
        · have hle : m ≤ i.1 := by omega
          rcases eq_or_lt_of_le hle with rfl | hlt'
          · linarith
          · linarith [hL_strict m i.1 hm i.2 hlt']
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · linarith
          · linarith [hL_strict (i.1 + 1) m hi hm hgt]
      · linarith [(hL_pt (i.1 + 1) hi).2.2, (hL_pt m hm).2.1]
    · have hi_last : i.1 = L.length - 1 := by omega
      rcases hθ_eq with rfl | h2pi
      · rcases eq_or_lt_of_le (show m ≤ i.1 by omega) with rfl | hlt'
        · linarith
        · linarith [hL_strict m i.1 hm i.2 hlt']
      · rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hgt
        · linarith
        · linarith [hL_strict 0 m (by omega) hm hgt]
  have hdisj_i : ∀ i j : Fin L.length, i ≠ j →
      Disjoint (openArc C (aOf i) (bOf i)) (openArc C (aOf j) (bOf j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro p ⟨t₁, h1a, h1b, rfl⟩ ⟨t₂, h2a, h2b, hpt⟩
    -- Normalize `t₁` and `t₂` modulo `2π` into `[0, 2π)`:
    have hnorm : ∀ k : Fin L.length, ∀ t : ℝ, aOf k < t → t < bOf k →
        ∃ t' : ℝ, 0 ≤ t' ∧ t' < 2 * Real.pi ∧ C.pt t' = C.pt t ∧
          (if hk : k.1 + 1 < L.length then L[k.1]'k.2 < t' ∧ t' < L[k.1 + 1]'hk
           else L[k.1]'k.2 < t' ∨ t' < L[0]'(by omega)) := by
      intro k t ha hb
      dsimp only [aOf, bOf] at ha hb
      split_ifs at hb with hk
      · refine ⟨t, le_trans (hL_pt k.1 k.2).2.1 (le_of_lt ha), lt_trans hb (hL_pt (k.1 + 1) hk).2.2, rfl, ?_⟩
        simp only [hk, ↓reduceDIte]; exact ⟨ha, hb⟩
      · by_cases hlt2 : t < 2 * Real.pi
        · refine ⟨t, le_trans (hL_pt k.1 k.2).2.1 (le_of_lt ha), hlt2, rfl, ?_⟩
          simp only [hk, ↓reduceDIte]; exact Or.inl ha
        · push Not at hlt2
          refine ⟨t - 2 * Real.pi, by linarith, by linarith [(hL_pt 0 (by omega)).2.2], ?_, ?_⟩
          · have := C.pt_add_two_pi (t - 2 * Real.pi)
            have heq' : t - 2 * Real.pi + 2 * Real.pi = t := by ring
            rw [heq'] at this; exact this.symm
          · simp only [hk, ↓reduceDIte]; exact Or.inr (by linarith)
    obtain ⟨u₁, hu1a, hu1b, hpu1, hcond1⟩ := hnorm i t₁ h1a h1b
    obtain ⟨u₂, hu2a, hu2b, hpu2, hcond2⟩ := hnorm j t₂ h2a h2b
    have hu_eq : u₁ = u₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact C.pt_ne_of_lt_two_pi hlt (by linarith) (hpu1.trans (hpt.trans hpu2.symm))
      · exact C.pt_ne_of_lt_two_pi hgt (by linarith) (hpu2.trans (hpt.symm.trans hpu1.symm))
    subst hu_eq
    split_ifs at hcond1 with hi <;> split_ifs at hcond2 with hj
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hle : L[i.1 + 1]'hi ≤ L[j.1]'j.2 := by
          rcases eq_or_lt_of_le (show i.1 + 1 ≤ j.1 by omega) with h | h
          · simp [h]
          · exact le_of_lt (hL_strict _ _ hi j.2 h)
        linarith
      · have hle : L[j.1 + 1]'hj ≤ L[i.1]'i.2 := by
          rcases eq_or_lt_of_le (show j.1 + 1 ≤ i.1 by omega) with h | h
          · simp [h]
          · exact le_of_lt (hL_strict _ _ hj i.2 h)
        linarith
    · have hle1 : L[i.1 + 1]'hi ≤ L[j.1]'j.2 := by
        rcases eq_or_lt_of_le (show i.1 + 1 ≤ j.1 by omega) with h | h
        · simp [h]
        · exact le_of_lt (hL_strict _ _ hi j.2 h)
      have hle0 : L[0]'(by omega) ≤ L[i.1]'i.2 := by
        rcases eq_or_lt_of_le (Nat.zero_le i.1) with h | h
        · simp [h]
        · exact le_of_lt (hL_strict 0 i.1 (by omega) i.2 h)
      rcases hcond2 with h | h <;> linarith
    · have hle1 : L[j.1 + 1]'hj ≤ L[i.1]'i.2 := by
        rcases eq_or_lt_of_le (show j.1 + 1 ≤ i.1 by omega) with h | h
        · simp [h]
        · exact le_of_lt (hL_strict _ _ hj i.2 h)
      have hle0 : L[0]'(by omega) ≤ L[j.1]'j.2 := by
        rcases eq_or_lt_of_le (Nat.zero_le j.1) with h | h
        · simp [h]
        · exact le_of_lt (hL_strict 0 j.1 (by omega) j.2 h)
      rcases hcond1 with h | h <;> linarith
    · exact hij (Fin.ext (by omega))
  -- Package `E_C := Finset.univ.image edgeOf`, `a_C`, `b_C`!
  let E_C : Finset (Sym2 Q) := Finset.univ.image edgeOf
  let idxOf (e : Sym2 Q) : Fin L.length :=
    if h : e ∈ E_C then (Finset.mem_image.mp h).choose else ⟨0, by omega⟩
  have hidx_eq : ∀ i : Fin L.length, idxOf (edgeOf i) = i := by
    intro i
    have hmem : edgeOf i ∈ E_C := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    unfold idxOf; simp only [hmem, ↓reduceDIte]
    exact hedge_inj (Finset.mem_image.mp hmem).choose_spec.2
  refine ⟨E_C, fun e => aOf (idxOf e), fun e => bOf (idxOf e), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [E_C]
    rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_fin, hL_len]
  · intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    change ptAt i ≠ ptAt (nextIdx i)
    intro h
    have hi := hpt_inj h
    have hv : i.1 = (i.1 + 1) % L.length := congrArg Fin.val hi
    by_cases h1' : i.1 + 1 < L.length
    · rw [Nat.mod_eq_of_lt h1'] at hv; omega
    · have : i.1 + 1 = L.length := by omega
      rw [this, Nat.mod_self] at hv; omega
  · intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    dsimp only; rw [hidx_eq i]; exact hba i
  · intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    dsimp only; rw [hidx_eq i]
    exact ⟨ptAt i, ptAt (nextIdx i), rfl, rfl, hb_pt i⟩
  · intro e he q hq
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    dsimp only; rw [hidx_eq i]; exact hnoQ_i i q hq
  · intro e₁ h1 e₂ h2 hne
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
    dsimp only; rw [hidx_eq i, hidx_eq j]
    exact hdisj_i i j (fun h => hne (congrArg edgeOf h))

set_option maxHeartbeats 600000 in
/-- **Mathialagan's Bipartite Distinct Distances Theorem (Stronger Per-Point Form, `[Ma21]`):**
There exists an absolute constant `c > 0` (`c = 1 / 24000`) such that for all finite sets
`P, Q ⊂ ℝ²` with `2 ≤ |P|` and `|P|³ ≤ |Q|`, there exists `p ∈ P` having at least
`c * √(|P| * |Q|)` distinct Euclidean distances to `Q`. -/
theorem mathialagan_bipartite_distances_per_point :
    ∃ c : ℝ, 0 < c ∧ ∀ (P Q : Finset P2),
      2 ≤ P.card → P.card ^ 3 ≤ Q.card →
      ∃ p ∈ P, c * Real.sqrt ((P.card : ℝ) * (Q.card : ℝ)) ≤ (distCountFrom p Q : ℝ) := by
  classical
  refine ⟨1 / 24000, by norm_num, ?_⟩
  intro P Q hm hmn
  set m := P.card
  set n := Q.card
  by_contra hnot
  push Not at hnot
  -- So EVERY `p ∈ P` has `(distCountFrom p Q : ℝ) < (1 / 24000) * √(m * n)`!
  -- Let `t := max_{p ∈ P} distCountFrom p Q` (an integer with `(t : ℝ) < √(m * n) / 24000`).
  have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
  let t : ℕ := (P.image (fun p => distCountFrom p Q)).max' (hP_ne.image _)
  have ht_ge : ∀ p ∈ P, distCountFrom p Q ≤ t := fun p hp =>
    Finset.le_max' (P.image (fun p => distCountFrom p Q)) (distCountFrom p Q) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have ht_lt : (t : ℝ) < (1 / 24000 : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ)) := by
    have hmem := Finset.max'_mem (P.image (fun p => distCountFrom p Q)) (hP_ne.image _)
    rcases Finset.mem_image.mp hmem with ⟨p₀, hp₀, hp₀_eq⟩
    dsimp only [t]; rw [← hp₀_eq]; exact hnot p₀ hp₀
  -- Case 1: `m < 128` — pick 2 distinct points `p₁, p₂ ∈ P`; by `circle2_inter_le_two`, `n ≤ 2 * t²`!
  by_cases hm_small : m < 128
  · obtain ⟨p₁, hp1, p₂, hp2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    let D₁ := Q.image (fun q => distSq2 p₁ q)
    let D₂ := Q.image (fun q => distSq2 p₂ q)
    have hD1 : D₁.card ≤ t := by rw [← distCountFrom_eq_distSq]; exact ht_ge p₁ hp1
    have hD2 : D₂.card ≤ t := by rw [← distCountFrom_eq_distSq]; exact ht_ge p₂ hp2
    -- Every fiber of `q ↦ (distSq2 p₁ q, distSq2 p₂ q)` in `Q` has size ≤ 2!
    have hfib : ∀ d ∈ D₁ ×ˢ D₂, (Q.filter (fun q => (distSq2 p₁ q, distSq2 p₂ q) = d)).card ≤ 2 := by
      rintro ⟨d₁, d₂⟩ _
      by_cases hd1 : d₁ = 0
      · subst hd1
        have hsub : Q.filter (fun q => (distSq2 p₁ q, distSq2 p₂ q) = (0, d₂)) ⊆ {p₁} := by
          intro q hq
          have heq := (Finset.mem_filter.mp hq).2
          have h0 : distSq2 p₁ q = 0 := congrArg Prod.fst heq
          exact Finset.mem_singleton.mpr (distSq2_eq_zero.mp h0).symm
        exact (Finset.card_le_card hsub).trans (by simp)
      · by_cases hd2 : d₂ = 0
        · subst hd2
          have hsub : Q.filter (fun q => (distSq2 p₁ q, distSq2 p₂ q) = (d₁, 0)) ⊆ {p₂} := by
            intro q hq
            have heq := (Finset.mem_filter.mp hq).2
            have h0 : distSq2 p₂ q = 0 := congrArg Prod.snd heq
            exact Finset.mem_singleton.mpr (distSq2_eq_zero.mp h0).symm
          exact (Finset.card_le_card hsub).trans (by simp)
        · by_cases hpos1 : 0 < d₁ ∧ 0 < d₂
          · let C₁ : Circle2 := ⟨p₁, Real.sqrt d₁, Real.sqrt_pos.mpr hpos1.1⟩
            let C₂ : Circle2 := ⟨p₂, Real.sqrt d₂, Real.sqrt_pos.mpr hpos1.2⟩
            have hCne : C₁ ≠ C₂ := fun h => hne12 (congrArg Circle2.center h)
            obtain ⟨q₁, q₂, hq⟩ := circle2_inter_le_two C₁ C₂ hCne
            have hsub : Q.filter (fun q => (distSq2 p₁ q, distSq2 p₂ q) = (d₁, d₂)) ⊆ {q₁, q₂} := by
              intro q hq'
              have heq := (Finset.mem_filter.mp hq').2
              have h1' : C₁.mem q := by
                change distSq2 q p₁ = Real.sqrt d₁ ^ 2
                rw [Real.sq_sqrt (le_of_lt hpos1.1)]
                have := congrArg Prod.fst heq; unfold distSq2 normSq2 sub2 at this ⊢; linarith
              have h2' : C₂.mem q := by
                change distSq2 q p₂ = Real.sqrt d₂ ^ 2
                rw [Real.sq_sqrt (le_of_lt hpos1.2)]
                have := congrArg Prod.snd heq; unfold distSq2 normSq2 sub2 at this ⊢; linarith
              rcases hq q h1' h2' with rfl | rfl <;> simp
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
          · have hempty : Q.filter (fun q => (distSq2 p₁ q, distSq2 p₂ q) = (d₁, d₂)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro q _ heq
              have h1' := congrArg Prod.fst heq
              have h2' := congrArg Prod.snd heq
              dsimp only at h1' h2'
              have hnn1 : 0 ≤ d₁ := h1' ▸ distSq2_nonneg p₁ q
              have hnn2 : 0 ≤ d₂ := h2' ▸ distSq2_nonneg p₂ q
              exact hpos1 ⟨lt_of_le_of_ne hnn1 (Ne.symm hd1), lt_of_le_of_ne hnn2 (Ne.symm hd2)⟩
            rw [hempty]; simp
    have hn_le : n ≤ 2 * t ^ 2 := by
      have hmaps : ∀ q ∈ Q, (distSq2 p₁ q, distSq2 p₂ q) ∈ D₁ ×ˢ D₂ := fun q hq =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
      have hsum : Q.card = ∑ d ∈ D₁ ×ˢ D₂, (Q.filter (fun q => (distSq2 p₁ q, distSq2 p₂ q) = d)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      have hle2 := Finset.sum_le_sum hfib
      rw [Finset.sum_const, smul_eq_mul, Finset.card_product] at hle2
      have : D₁.card * D₂.card ≤ t * t := Nat.mul_le_mul hD1 hD2
      nlinarith
    have hn_r : (n : ℝ) ≤ 2 * (t : ℝ) ^ 2 := by exact_mod_cast hn_le
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hm_le_r : (m : ℝ) ≤ 128 := by exact_mod_cast (le_of_lt hm_small)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (pow_pos (by omega : 0 < m) 3) hmn)
    have hsq_lt : (t : ℝ) ^ 2 < ((1 / 24000 : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ))) ^ 2 := by
      nlinarith [Real.sqrt_nonneg ((m : ℝ) * (n : ℝ))]
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq_lt
    nlinarith
  -- Case 2: `128 ≤ m`!
  push Not at hm_small
  -- Build the family `𝒞` of circles centered at `p ∈ P` with positive radius and `≥ 3` points of `Q`!
  let 𝒞 : Finset Circle2 :=
    P.biUnion (fun p =>
      ((Q.image (fun q => distSq2 p q)).filter (fun d => 0 < d)).attach.image
        (fun d => (⟨p, Real.sqrt d.1, Real.sqrt_pos.mpr (Finset.mem_filter.mp d.2).2⟩ : Circle2)))
    |>.filter (fun C => 3 ≤ (Q.filter C.mem).card)
  have h𝒞_card : 𝒞.card ≤ m * t := by
    have h1 : 𝒞.card ≤ (P.biUnion (fun p =>
      ((Q.image (fun q => distSq2 p q)).filter (fun d => 0 < d)).attach.image
        (fun d => (⟨p, Real.sqrt d.1, Real.sqrt_pos.mpr (Finset.mem_filter.mp d.2).2⟩ : Circle2)))).card :=
      Finset.card_filter_le _ _
    have h2 := Finset.card_biUnion_le (s := P) (t := fun p =>
      ((Q.image (fun q => distSq2 p q)).filter (fun d => 0 < d)).attach.image
        (fun d => (⟨p, Real.sqrt d.1, Real.sqrt_pos.mpr (Finset.mem_filter.mp d.2).2⟩ : Circle2)))
    have h3 : ∀ p ∈ P,
        (((Q.image (fun q => distSq2 p q)).filter (fun d => 0 < d)).attach.image
          (fun d => (⟨p, Real.sqrt d.1, Real.sqrt_pos.mpr (Finset.mem_filter.mp d.2).2⟩ : Circle2))).card ≤ t := by
      intro p hp
      calc _ ≤ ((Q.image (fun q => distSq2 p q)).filter (fun d => 0 < d)).attach.card := Finset.card_image_le
        _ = ((Q.image (fun q => distSq2 p q)).filter (fun d => 0 < d)).card := Finset.card_attach
        _ ≤ (Q.image (fun q => distSq2 p q)).card := Finset.card_filter_le _ _
        _ = distCountFrom p Q := (distCountFrom_eq_distSq p Q).symm
        _ ≤ t := ht_ge p hp
    have h4 := Finset.sum_le_sum h3
    rw [Finset.sum_const, smul_eq_mul] at h4
    exact h1.trans (h2.trans h4)
  have h𝒞_center : ∀ C ∈ 𝒞, C.center ∈ P := by
    intro C hC
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hC).1 with ⟨p, hp, hC'⟩
    rcases Finset.mem_image.mp hC' with ⟨d, _, rfl⟩
    exact hp
  have h𝒞_per_p : ∀ p ∈ P, (𝒞.filter (fun C => C.center = p)).card ≤ t := by
    intro p hp
    have hsub : 𝒞.filter (fun C => C.center = p) ⊆
        ((Q.image (fun q => distSq2 p q)).filter (fun d => 0 < d)).attach.image
          (fun d => (⟨p, Real.sqrt d.1, Real.sqrt_pos.mpr (Finset.mem_filter.mp d.2).2⟩ : Circle2)) := by
      intro C hC
      rcases Finset.mem_filter.mp hC with ⟨hC𝒞, hCp⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hC𝒞).1 with ⟨p', _, hC'⟩
      rcases Finset.mem_image.mp hC' with ⟨d, hd, rfl⟩
      dsimp only at hCp; subst hCp
      exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
    calc (𝒞.filter (fun C => C.center = p)).card
        ≤ _ := Finset.card_le_card hsub
      _ ≤ ((Q.image (fun q => distSq2 p q)).filter (fun d => 0 < d)).attach.card := Finset.card_image_le
      _ = ((Q.image (fun q => distSq2 p q)).filter (fun d => 0 < d)).card := Finset.card_attach
      _ ≤ (Q.image (fun q => distSq2 p q)).card := Finset.card_filter_le _ _
      _ = distCountFrom p Q := (distCountFrom_eq_distSq p Q).symm
      _ ≤ t := ht_ge p hp
  -- Total incidences on kept circles: `∑ C ∈ 𝒞, (Q.filter C.mem).card + 2 * m * t ≥ m * n`!
  have hinc_ge : m * n ≤ (∑ C ∈ 𝒞, (Q.filter C.mem).card) + 2 * m * t := by
    have hper_p : ∀ p ∈ P, n ≤ (∑ C ∈ 𝒞.filter (fun C => C.center = p), (Q.filter C.mem).card) + 2 * t := by
      intro p hp
      let D := Q.image (fun q => distSq2 p q)
      have hD_le : D.card ≤ t := by rw [← distCountFrom_eq_distSq]; exact ht_ge p hp
      have hQ_part : n = ∑ d ∈ D, (Q.filter (fun q => distSq2 p q = d)).card :=
        Finset.card_eq_sum_card_fiberwise (fun q hq => Finset.mem_image_of_mem _ hq)
      let D_big := D.filter (fun d => 0 < d ∧ 3 ≤ (Q.filter (fun q => distSq2 p q = d)).card)
      let D_small := D.filter (fun d => ¬ (0 < d ∧ 3 ≤ (Q.filter (fun q => distSq2 p q = d)).card))
      have hsplit : ∑ d ∈ D, (Q.filter (fun q => distSq2 p q = d)).card =
          (∑ d ∈ D_big, (Q.filter (fun q => distSq2 p q = d)).card) +
          (∑ d ∈ D_small, (Q.filter (fun q => distSq2 p q = d)).card) :=
        (Finset.sum_filter_add_sum_filter_not D _ _).symm
      have hsmall_le : ∑ d ∈ D_small, (Q.filter (fun q => distSq2 p q = d)).card ≤ 2 * t := by
        have hle2 : ∀ d ∈ D_small, (Q.filter (fun q => distSq2 p q = d)).card ≤ 2 := by
          intro d hd
          rcases Finset.mem_filter.mp hd with ⟨hdD, hnot_big⟩
          by_cases hd0 : d = 0
          · subst hd0
            have hsub : Q.filter (fun q => distSq2 p q = 0) ⊆ {p} := fun q hq =>
              Finset.mem_singleton.mpr (distSq2_eq_zero.mp (Finset.mem_filter.mp hq).2).symm
            exact (Finset.card_le_card hsub).trans (by simp)
          · rcases Finset.mem_image.mp hdD with ⟨q₀, _, rfl⟩
            have hpos : 0 < distSq2 p q₀ := lt_of_le_of_ne (distSq2_nonneg _ _) (Ne.symm hd0)
            have : ¬ 3 ≤ (Q.filter (fun q => distSq2 p q = distSq2 p q₀)).card := fun h => hnot_big ⟨hpos, h⟩
            omega
        calc ∑ d ∈ D_small, (Q.filter (fun q => distSq2 p q = d)).card
            ≤ ∑ _d ∈ D_small, 2 := Finset.sum_le_sum hle2
          _ = D_small.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ D.card * 2 := Nat.mul_le_mul_right 2 (Finset.card_filter_le _ _)
          _ ≤ t * 2 := Nat.mul_le_mul_right 2 hD_le
          _ = 2 * t := by ring
      have hbig_le : ∑ d ∈ D_big, (Q.filter (fun q => distSq2 p q = d)).card ≤
          ∑ C ∈ 𝒞.filter (fun C => C.center = p), (Q.filter C.mem).card := by
        let f : ℝ → Circle2 := fun d => if h : 0 < d then ⟨p, Real.sqrt d, Real.sqrt_pos.mpr h⟩ else ⟨p, 1, zero_lt_one⟩
        have hf_mem : ∀ d ∈ D_big, f d ∈ 𝒞.filter (fun C => C.center = p) := by
          intro d hd
          rcases Finset.mem_filter.mp hd with ⟨hdD, hdpos, hd3⟩
          have hfd : f d = ⟨p, Real.sqrt d, Real.sqrt_pos.mpr hdpos⟩ := by simp only [f, hdpos, ↓reduceDIte]
          rw [hfd, Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩, ?_⟩, rfl⟩
          · exact Finset.mem_image.mpr ⟨⟨d, Finset.mem_filter.mpr ⟨hdD, hdpos⟩⟩, Finset.mem_attach _ _, rfl⟩
          · have hflt : Q.filter (⟨p, Real.sqrt d, Real.sqrt_pos.mpr hdpos⟩ : Circle2).mem =
                Q.filter (fun q => distSq2 p q = d) := by
              ext q; simp only [Finset.mem_filter, Circle2.mem]
              rw [Real.sq_sqrt (le_of_lt hdpos)]
              have hsym : distSq2 q p = distSq2 p q := by unfold distSq2 normSq2 sub2; ring
              rw [hsym]
            rw [hflt]; exact hd3
        have hf_inj : Set.InjOn f D_big := by
          intro d₁ h1 d₂ h2 heq
          have hp1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2.1
          have hp2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2.1
          dsimp only [f] at heq; simp only [hp1, hp2, ↓reduceDIte] at heq
          have hsq : Real.sqrt d₁ = Real.sqrt d₂ := congrArg Circle2.radius heq
          exact (Real.sqrt_inj (le_of_lt hp1) (le_of_lt hp2)).mp hsq
        have hsum_img : ∑ d ∈ D_big, (Q.filter (fun q => distSq2 p q = d)).card =
            ∑ C ∈ D_big.image f, (Q.filter C.mem).card := by
          rw [Finset.sum_image hf_inj]
          refine Finset.sum_congr rfl (fun d hd => ?_)
          have hdpos := (Finset.mem_filter.mp hd).2.1
          have hfd : f d = ⟨p, Real.sqrt d, Real.sqrt_pos.mpr hdpos⟩ := by simp only [f, hdpos, ↓reduceDIte]
          rw [hfd]
          congr 1; ext q; simp only [Finset.mem_filter, Circle2.mem]
          rw [Real.sq_sqrt (le_of_lt hdpos)]
          have hsym : distSq2 q p = distSq2 p q := by unfold distSq2 normSq2 sub2; ring
          rw [hsym]
        rw [hsum_img]
        exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hf_mem)
      omega
    have hsum_p := Finset.sum_le_sum hper_p
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum_p
    have hpart_𝒞 : ∑ p ∈ P, ∑ C ∈ 𝒞.filter (fun C => C.center = p), (Q.filter C.mem).card =
        ∑ C ∈ 𝒞, (Q.filter C.mem).card :=
      Finset.sum_fiberwise_of_maps_to h𝒞_center (fun C => (Q.filter C.mem).card)
    rw [hpart_𝒞] at hsum_p
    have hmul : m * (2 * t) = 2 * m * t := by ring
    change m * n ≤ (∑ C ∈ 𝒞, (Q.filter C.mem).card) + m * (2 * t) at hsum_p
    rw [hmul] at hsum_p
    exact hsum_p
  -- For each circle `C ∈ 𝒞`, extract its `(Q.filter C.mem).card` consecutive circular arcs via `circle_consecutive_arcs`!
  let arcsData (C : Circle2) (hC : C ∈ 𝒞) :=
    circle_consecutive_arcs Q C (Finset.mem_filter.mp hC).2
  let E_of (C : Circle2) : Finset (Sym2 Q) :=
    if hC : C ∈ 𝒞 then (arcsData C hC).choose else ∅
  let a_of (C : Circle2) : Sym2 Q → ℝ :=
    if hC : C ∈ 𝒞 then (arcsData C hC).choose_spec.choose else fun _ => 0
  let b_of (C : Circle2) : Sym2 Q → ℝ :=
    if hC : C ∈ 𝒞 then (arcsData C hC).choose_spec.choose_spec.choose else fun _ => 0
  have harcs_spec : ∀ C (hC : C ∈ 𝒞),
      (E_of C).card = (Q.filter C.mem).card ∧
      (∀ e ∈ E_of C, ¬ e.IsDiag) ∧
      (∀ e ∈ E_of C, a_of C e < b_of C e ∧ b_of C e - a_of C e < 2 * Real.pi) ∧
      (∀ e ∈ E_of C, ∃ u v : Q, e = s(u, v) ∧ C.pt (a_of C e) = u.1 ∧ C.pt (b_of C e) = v.1) ∧
      (∀ e ∈ E_of C, ∀ q ∈ Q, q ∉ openArc C (a_of C e) (b_of C e)) ∧
      (∀ e₁ ∈ E_of C, ∀ e₂ ∈ E_of C, e₁ ≠ e₂ →
        Disjoint (openArc C (a_of C e₁) (b_of C e₁)) (openArc C (a_of C e₂) (b_of C e₂))) := by
    intro C hC
    unfold E_of a_of b_of
    simp only [hC, ↓reduceDIte]
    exact (arcsData C hC).choose_spec.choose_spec.choose_spec
  -- Total set of circle-arc pairs `𝒜 := {(C, e) : C ∈ 𝒞, e ∈ E_of C}`:
  let 𝒜 : Finset (Circle2 × Sym2 Q) := 𝒞.biUnion (fun C => (E_of C).image (fun e => (C, e)))
  have h𝒜_mem : ∀ Ce : Circle2 × Sym2 Q, Ce ∈ 𝒜 ↔ Ce.1 ∈ 𝒞 ∧ Ce.2 ∈ E_of Ce.1 := by
    rintro ⟨C, e⟩
    simp only [𝒜, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨C', hC', e', he', rfl, rfl⟩; exact ⟨hC', he'⟩
    · rintro ⟨hC, he⟩; exact ⟨C, hC, e, he, rfl, rfl⟩
  have h𝒜_card : 𝒜.card = ∑ C ∈ 𝒞, (Q.filter C.mem).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun C hC => ?_)
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
      exact (harcs_spec C hC).1
    · intro C₁ _ C₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  -- Split `𝒜` into simple edges (unique circle) vs multi-edges (≥ 2 circles):
  let 𝒜_multi : Finset (Circle2 × Sym2 Q) :=
    𝒜.filter (fun Ce => ∃ C' ∈ 𝒞, C' ≠ Ce.1 ∧ Ce.2 ∈ E_of C')
  let 𝒜_simple : Finset (Circle2 × Sym2 Q) :=
    𝒜.filter (fun Ce => ¬ ∃ C' ∈ 𝒞, C' ≠ Ce.1 ∧ Ce.2 ∈ E_of C')
  have h𝒜_split : 𝒜.card = 𝒜_simple.card + 𝒜_multi.card := by
    have h := Finset.card_filter_add_card_filter_not (s := 𝒜)
      (p := fun Ce => ∃ C' ∈ 𝒞, C' ≠ Ce.1 ∧ Ce.2 ∈ E_of C')
    change 𝒜_multi.card + 𝒜_simple.card = 𝒜.card at h
    omega
  -- Helper: perpendicular bisector of an unordered pair `e : Sym2 Q`!
  let bisOf : Sym2 Q → Set P2 := Sym2.lift ⟨fun u v => perpBisector u.1 v.1, fun u v => perpBisector_symm u.1 v.1⟩
  have hbis_mk : ∀ u v : Q, bisOf s(u, v) = perpBisector u.1 v.1 := fun _ _ => rfl
  -- Every `(C, e) ∈ 𝒜_multi` has `IsAffineLine (bisOf e)`, `C.center ∈ bisOf e`, AND `2 ≤ (P.filter (· ∈ bisOf e)).card`!
  have hmulti_rich : ∀ Ce ∈ 𝒜_multi,
      IsAffineLine (bisOf Ce.2) ∧ Ce.1.center ∈ bisOf Ce.2 ∧ 2 ≤ (P.filter (fun p => p ∈ bisOf Ce.2)).card := by
    rintro ⟨C, e⟩ hCe
    rcases Finset.mem_filter.mp hCe with ⟨hmem, C', hC'𝒞, hC'ne, he'⟩
    rcases (h𝒜_mem (C, e)).mp hmem with ⟨hC𝒞, he⟩
    obtain ⟨u, v, heq, hu, hv⟩ := (harcs_spec C hC𝒞).2.2.2.1 e he
    have huv : u.1 ≠ v.1 := by
      have hnd := (harcs_spec C hC𝒞).2.1 e he
      rw [heq] at hnd; intro h; exact hnd (Subtype.ext h)
    have haff : IsAffineLine (bisOf e) := by rw [heq, hbis_mk]; exact perpBisector_isAffineLine huv
    have hC_on : C.center ∈ bisOf e := by
      rw [heq, hbis_mk]; change distSq2 C.center u.1 = distSq2 C.center v.1
      have h1 : distSq2 u.1 C.center = C.radius ^ 2 := hu ▸ C.pt_mem _
      have h2 : distSq2 v.1 C.center = C.radius ^ 2 := hv ▸ C.pt_mem _
      unfold distSq2 normSq2 sub2 at h1 h2 ⊢; linarith
    obtain ⟨u', v', heq', hu', hv'⟩ := (harcs_spec C' hC'𝒞).2.2.2.1 e he'
    have hC'_on : C'.center ∈ bisOf e := by
      rw [heq', hbis_mk]; change distSq2 C'.center u'.1 = distSq2 C'.center v'.1
      have h1 : distSq2 u'.1 C'.center = C'.radius ^ 2 := hu' ▸ C'.pt_mem _
      have h2 : distSq2 v'.1 C'.center = C'.radius ^ 2 := hv' ▸ C'.pt_mem _
      unfold distSq2 normSq2 sub2 at h1 h2 ⊢; linarith
    have hne_center : C.center ≠ C'.center := by
      intro hc
      -- Both `C` and `C'` pass through `u.1`, so same center implies same radius!
      have hu_on_C : distSq2 u.1 C.center = C.radius ^ 2 := hu ▸ C.pt_mem _
      have hu_on_C' : distSq2 u.1 C'.center = C'.radius ^ 2 := by
        have hpair : s(u, v) = s(u', v') := heq.symm.trans heq'
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hu' ▸ C'.pt_mem _
        · exact hv' ▸ C'.pt_mem _
      rw [hc] at hu_on_C
      have hrad : C.radius = C'.radius := by nlinarith [C.radius_pos, C'.radius_pos]
      exact hC'ne (Circle2.ext hc.symm hrad.symm)
    have hpair_sub : ({C.center, C'.center} : Finset P2) ⊆ P.filter (fun p => p ∈ bisOf e) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact Finset.mem_filter.mpr ⟨h𝒞_center C hC𝒞, hC_on⟩
      · rw [Finset.mem_singleton.mp hp']
        exact Finset.mem_filter.mpr ⟨h𝒞_center C' hC'𝒞, hC'_on⟩
    refine ⟨haff, hC_on, ?_⟩
    calc 2 = ({C.center, C'.center} : Finset P2).card := (Finset.card_pair hne_center).symm
      _ ≤ (P.filter (fun p => p ∈ bisOf e)).card := Finset.card_le_card hpair_sub
  -- Dyadic rich-bisector bound: `(𝒜_multi.card : ℝ) ≤ 6000 * t * m ^ 2`!
  have hmulti_bound : (𝒜_multi.card : ℝ) ≤ 6000 * (t : ℝ) * (m : ℝ) ^ 2 := by
    let K := Nat.log 2 m
    let L_all : Finset (Set P2) := 𝒜_multi.image (fun Ce => bisOf Ce.2)
    let L_i (i : ℕ) : Finset (Set P2) :=
      L_all.filter (fun ℓ => 2 ^ i ≤ (P.filter (fun p => p ∈ ℓ)).card ∧ (P.filter (fun p => p ∈ ℓ)).card < 2 ^ (i + 1))
    -- Every `ℓ ∈ L_all` lies in `L_i (Nat.log 2 |P ∩ ℓ|)` with `1 ≤ Nat.log 2 |P ∩ ℓ| ≤ K`!
    have hL_cover : ∀ Ce ∈ 𝒜_multi,
        Nat.log 2 (P.filter (fun p => p ∈ bisOf Ce.2)).card ∈ Finset.Icc 1 K ∧
        bisOf Ce.2 ∈ L_i (Nat.log 2 (P.filter (fun p => p ∈ bisOf Ce.2)).card) := by
      intro Ce hCe
      have hrich := (hmulti_rich Ce hCe).2.2
      set c := (P.filter (fun p => p ∈ bisOf Ce.2)).card
      have hc_le : c ≤ m := Finset.card_filter_le _ _
      have hlog_ge1 : 1 ≤ Nat.log 2 c := by
        have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (show 2 ^ 1 ≤ c by omega)
        exact this
      have hlog_leK : Nat.log 2 c ≤ K := Nat.log_mono_right hc_le
      refine ⟨Finset.mem_Icc.mpr ⟨hlog_ge1, hlog_leK⟩, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hCe, ?_, ?_⟩⟩
      · exact Nat.pow_log_le_self 2 (by omega)
      · exact Nat.lt_pow_succ_log_self (by norm_num) c
    -- For each `i ∈ Icc 1 K` and each `ℓ ∈ L_i i`, at most `4 * t * 2^i` elements of `𝒜_multi` map to `ℓ`!
    have hfib_line : ∀ i ∈ Finset.Icc 1 K, ∀ ℓ ∈ L_i i,
        (𝒜_multi.filter (fun Ce => bisOf Ce.2 = ℓ)).card ≤ 4 * t * 2 ^ i := by
      intro i _ ℓ hℓ
      rcases Finset.mem_filter.mp hℓ with ⟨hℓ_all, _, hℓ_lt⟩
      rcases Finset.mem_image.mp hℓ_all with ⟨Ce₀, hCe₀, rfl⟩
      have haff := (hmulti_rich Ce₀ hCe₀).1
      let Pℓ := P.filter (fun p => p ∈ bisOf Ce₀.2)
      let 𝒞ℓ := 𝒞.filter (fun C => C.center ∈ Pℓ)
      have h𝒞ℓ_card : 𝒞ℓ.card ≤ Pℓ.card * t := by
        have hpart : 𝒞ℓ.card = ∑ p ∈ Pℓ, (𝒞ℓ.filter (fun C => C.center = p)).card :=
          Finset.card_eq_sum_card_fiberwise (fun C hC => (Finset.mem_filter.mp hC).2)
        rw [hpart]
        calc ∑ p ∈ Pℓ, (𝒞ℓ.filter (fun C => C.center = p)).card
            ≤ ∑ p ∈ Pℓ, (𝒞.filter (fun C => C.center = p)).card :=
              Finset.sum_le_sum (fun p _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
          _ ≤ ∑ _p ∈ Pℓ, t := Finset.sum_le_sum (fun p hp => h𝒞_per_p p (Finset.mem_filter.mp hp).1)
          _ = Pℓ.card * t := by rw [Finset.sum_const, smul_eq_mul]
      -- Every `(C, e) ∈ 𝒜_multi.filter (bisOf · = bisOf Ce₀.2)` has `C ∈ 𝒞ℓ`!
      have hmaps_C : ∀ Ce ∈ 𝒜_multi.filter (fun Ce => bisOf Ce.2 = bisOf Ce₀.2), Ce.1 ∈ 𝒞ℓ := by
        intro Ce hCe
        rcases Finset.mem_filter.mp hCe with ⟨hCeM, hbis_eq⟩
        have hC𝒞 := ((h𝒜_mem Ce).mp (Finset.mem_filter.mp hCeM).1).1
        have hC_on := (hmulti_rich Ce hCeM).2.1
        rw [hbis_eq] at hC_on
        exact Finset.mem_filter.mpr ⟨hC𝒞, Finset.mem_filter.mpr ⟨h𝒞_center Ce.1 hC𝒞, hC_on⟩⟩
      -- For each `C ∈ 𝒞ℓ`, at most 2 edges in `E_of C` have `bisOf e = bisOf Ce₀.2` (by `circle2_bisector_arcs_le_two`)!
      have hper_C : ∀ C ∈ 𝒞ℓ, ((𝒜_multi.filter (fun Ce => bisOf Ce.2 = bisOf Ce₀.2)).filter (fun Ce => Ce.1 = C)).card ≤ 2 := by
        intro C hC
        have hC𝒞 : C ∈ 𝒞 := (Finset.mem_filter.mp hC).1
        let I_C : Finset (Sym2 Q) := (E_of C).filter (fun e => bisOf e = bisOf Ce₀.2)
        have hle_IC : ((𝒜_multi.filter (fun Ce => bisOf Ce.2 = bisOf Ce₀.2)).filter (fun Ce => Ce.1 = C)).card ≤ I_C.card := by
          refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
          · intro Ce hCe
            rcases Finset.mem_filter.mp (Finset.mem_coe.mp hCe) with ⟨h1, h2⟩
            rcases Finset.mem_filter.mp h1 with ⟨hM, hbis_eq⟩
            have he := ((h𝒜_mem Ce).mp (Finset.mem_filter.mp hM).1).2
            rw [h2] at he
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨he, hbis_eq⟩)
          · intro x hx y hy heq
            have hx1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
            have hy1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
            exact Prod.ext (hx1.trans hy1.symm) heq
        have hIC_le2 : I_C.card ≤ 2 := by
          apply circle2_bisector_arcs_le_two C haff I_C (a_of C) (b_of C)
          · intro e he; exact ((harcs_spec C hC𝒞).2.2.1 e (Finset.mem_filter.mp he).1).1
          · intro e he; exact ((harcs_spec C hC𝒞).2.2.1 e (Finset.mem_filter.mp he).1).2
          · intro e₁ h1 e₂ h2 hne
            exact (harcs_spec C hC𝒞).2.2.2.2.2 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hne
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heC, hbis_eq⟩
            obtain ⟨u, v, heq, hu, hv⟩ := (harcs_spec C hC𝒞).2.2.2.1 e heC
            rw [hu, hv, ← hbis_mk, ← heq, hbis_eq]
        exact hle_IC.trans hIC_le2
      have hcard_sum : (𝒜_multi.filter (fun Ce => bisOf Ce.2 = bisOf Ce₀.2)).card =
          ∑ C ∈ 𝒞ℓ, ((𝒜_multi.filter (fun Ce => bisOf Ce.2 = bisOf Ce₀.2)).filter (fun Ce => Ce.1 = C)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps_C
      rw [hcard_sum]
      calc ∑ C ∈ 𝒞ℓ, ((𝒜_multi.filter (fun Ce => bisOf Ce.2 = bisOf Ce₀.2)).filter (fun Ce => Ce.1 = C)).card
          ≤ ∑ _C ∈ 𝒞ℓ, 2 := Finset.sum_le_sum hper_C
        _ = 𝒞ℓ.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Pℓ.card * t) * 2 := Nat.mul_le_mul_right 2 h𝒞ℓ_card
        _ ≤ (2 ^ (i + 1) * t) * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right t (le_of_lt hℓ_lt))
        _ = 4 * t * 2 ^ i := by rw [pow_succ]; ring
    -- Sum over `i ∈ Finset.Icc 1 K` and apply `JSP000888.rich_lines_bound` to each `L_i i`!
    have hcard_dyadic : 𝒜_multi.card ≤ ∑ i ∈ Finset.Icc 1 K, (L_i i).card * (4 * t * 2 ^ i) := by
      have hpart1 : 𝒜_multi.card = ∑ i ∈ Finset.Icc 1 K,
          (𝒜_multi.filter (fun Ce => Nat.log 2 (P.filter (fun p => p ∈ bisOf Ce.2)).card = i)).card :=
        Finset.card_eq_sum_card_fiberwise (fun Ce hCe => (hL_cover Ce hCe).1)
      rw [hpart1]
      refine Finset.sum_le_sum (fun i hi => ?_)
      let 𝒜_i := 𝒜_multi.filter (fun Ce => Nat.log 2 (P.filter (fun p => p ∈ bisOf Ce.2)).card = i)
      have hmaps_L : ∀ Ce ∈ 𝒜_i, bisOf Ce.2 ∈ L_i i := by
        intro Ce hCe
        rcases Finset.mem_filter.mp hCe with ⟨hCeM, hlog⟩
        rw [← hlog]; exact (hL_cover Ce hCeM).2
      rw [Finset.card_eq_sum_card_fiberwise hmaps_L]
      calc ∑ ℓ ∈ L_i i, (𝒜_i.filter (fun Ce => bisOf Ce.2 = ℓ)).card
          ≤ ∑ ℓ ∈ L_i i, (𝒜_multi.filter (fun Ce => bisOf Ce.2 = ℓ)).card :=
            Finset.sum_le_sum (fun ℓ _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
        _ ≤ ∑ _ℓ ∈ L_i i, (4 * t * 2 ^ i) := Finset.sum_le_sum (fun ℓ hℓ => hfib_line i hi ℓ hℓ)
        _ = (L_i i).card * (4 * t * 2 ^ i) := by rw [Finset.sum_const, smul_eq_mul]
    have hcard_r : (𝒜_multi.card : ℝ) ≤ ∑ i ∈ Finset.Icc 1 K, ((L_i i).card : ℝ) * (4 * (t : ℝ) * (2 : ℝ) ^ i) := by
      exact_mod_cast hcard_dyadic
    have hterm_le : ∀ i ∈ Finset.Icc 1 K,
        ((L_i i).card : ℝ) * (4 * (t : ℝ) * (2 : ℝ) ^ i) ≤
          16384 * (t : ℝ) * (m : ℝ) ^ 2 * ((1 : ℝ) / 4) ^ i + 64 * (t : ℝ) * (m : ℝ) := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have h2i_ge2 : 2 ≤ 2 ^ i := by
        calc 2 = 2 ^ 1 := by ring
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi1
      have hrb := JSP000888.rich_lines_bound P (L_i i) (2 ^ i) h2i_ge2
        (fun ℓ hℓ => by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hℓ).1 with ⟨Ce, hCe, rfl⟩
          exact (hmulti_rich Ce hCe).1)
        (fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2.1)
      have h2i_pos : (0 : ℝ) < (2 : ℝ) ^ i := pow_pos (by norm_num) i
      have hmul := mul_le_mul_of_nonneg_right hrb
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg t)) (le_of_lt h2i_pos))
      have hcast : ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := by push_cast; rfl
      rw [hcast] at hmul
      have hsimp : (4096 * (m : ℝ) ^ 2 / ((2 : ℝ) ^ i) ^ 3 + 16 * (m : ℝ) / (2 : ℝ) ^ i) *
            (4 * (t : ℝ) * (2 : ℝ) ^ i) =
          16384 * (t : ℝ) * (m : ℝ) ^ 2 * ((1 : ℝ) / 4) ^ i + 64 * (t : ℝ) * (m : ℝ) := by
        have h4 : ((1 : ℝ) / 4) ^ i = 1 / ((2 : ℝ) ^ i) ^ 2 := by
          rw [div_pow, one_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        rw [h4]; field_simp [ne_of_gt h2i_pos]; ring
      linarith only [hmul, hsimp]
    have hsum_le := Finset.sum_le_sum hterm_le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_le
    have hK_le : ((K + 1 - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      have h1 : K + 1 - 1 = K := by omega
      rw [h1]
      exact_mod_cast (Nat.log_le_self 2 m)
    have hgeo := sum_inv_four_pow_le K
    have htm2_nn : (0 : ℝ) ≤ 16384 * (t : ℝ) * (m : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg t)) (sq_nonneg _)
    have htm_nn : (0 : ℝ) ≤ 64 * (t : ℝ) * (m : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg t)) (Nat.cast_nonneg m)
    have hpart1 : 16384 * (t : ℝ) * (m : ℝ) ^ 2 * ∑ i ∈ Finset.Icc 1 K, ((1 : ℝ) / 4) ^ i ≤
        16384 * (t : ℝ) * (m : ℝ) ^ 2 * (1 / 3) := mul_le_mul_of_nonneg_left hgeo htm2_nn
    have hpart2 : ((K + 1 - 1 : ℕ) : ℝ) * (64 * (t : ℝ) * (m : ℝ)) ≤ (m : ℝ) * (64 * (t : ℝ) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hK_le htm_nn
    have htm2_nn' : (0 : ℝ) ≤ (t : ℝ) * (m : ℝ) ^ 2 := mul_nonneg (Nat.cast_nonneg t) (sq_nonneg _)
    linarith only [hcard_r, hsum_le, hpart1, hpart2, htm2_nn']
  -- Now lower-bound `𝒜_simple.card ≥ (1 / 2) * m * n`!
  have hsimple_ge : (1 / 2 : ℝ) * (m : ℝ) * (n : ℝ) ≤ (𝒜_simple.card : ℝ) := by
    have hmn_nn : (0 : ℝ) ≤ (m : ℝ) * (n : ℝ) := mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)
    have hm2_sqrt : (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * (n : ℝ)) ≤ (m : ℝ) * (n : ℝ) := by
      have h1 : ((m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) * (n : ℝ))) ^ 2 ≤ ((m : ℝ) * (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hmn_nn]
        have hm3 : (m : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast hmn
        have hmul := mul_le_mul_of_nonneg_right hm3 (mul_nonneg (sq_nonneg (m : ℝ)) (Nat.cast_nonneg n))
        linarith only [hmul]
      nlinarith only [h1, mul_nonneg (sq_nonneg (m : ℝ)) (Real.sqrt_nonneg ((m : ℝ) * (n : ℝ))), hmn_nn]
    have ht_m2 : (t : ℝ) * (m : ℝ) ^ 2 ≤ (1 / 24000 : ℝ) * (m : ℝ) * (n : ℝ) := by
      have h1 : (t : ℝ) * (m : ℝ) ^ 2 ≤ ((1 / 24000 : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ))) * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_of_lt ht_lt) (sq_nonneg _)
      linarith only [h1, hm2_sqrt]
    have ht_m : (t : ℝ) * (m : ℝ) ≤ (1 / 24000 : ℝ) * (m : ℝ) * (n : ℝ) := by
      have h1 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        nlinarith only [hm1]
      have h2 : (t : ℝ) * (m : ℝ) ≤ (t : ℝ) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg t)
      linarith only [h2, ht_m2]
    have hinc_r : (m : ℝ) * (n : ℝ) ≤ (𝒜.card : ℝ) + 2 * (m : ℝ) * (t : ℝ) := by
      rw [h𝒜_card]; exact_mod_cast hinc_ge
    have hsplit_r : (𝒜.card : ℝ) = (𝒜_simple.card : ℝ) + (𝒜_multi.card : ℝ) := by exact_mod_cast h𝒜_split
    linarith only [hinc_r, hsplit_r, hmulti_bound, ht_m2, ht_m]
  -- Build the simple graph `G'` on `Q` with edge set `E_simple := 𝒜_simple.image Prod.snd`!
  let E_simple : Finset (Sym2 Q) := 𝒜_simple.image Prod.snd
  have hE_inj : Set.InjOn Prod.snd (𝒜_simple : Set (Circle2 × Sym2 Q)) := by
    rintro ⟨C₁, e₁⟩ h1 ⟨C₂, e₂⟩ h2 heq
    dsimp only at heq; subst heq
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h1) with ⟨h1𝒜, h1uniq⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp h2) with ⟨h2𝒜, _⟩
    rcases (h𝒜_mem (C₂, e₁)).mp h2𝒜 with ⟨hC2𝒞, he2⟩
    by_contra hne
    have hCne : C₂ ≠ C₁ := fun h => hne (Prod.ext h.symm rfl)
    exact h1uniq ⟨C₂, hC2𝒞, hCne, he2⟩
  have hE_card : E_simple.card = 𝒜_simple.card := Finset.card_image_of_injOn hE_inj
  let G' : SimpleGraph Q :=
    { Adj := fun u v => s(u, v) ∈ E_simple
      symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun u h => by
        rcases Finset.mem_image.mp h with ⟨⟨C, e⟩, hCe, heq⟩
        have hC𝒞 := ((h𝒜_mem (C, e)).mp (Finset.mem_filter.mp hCe).1).1
        have heC := ((h𝒜_mem (C, e)).mp (Finset.mem_filter.mp hCe).1).2
        have hnd := (harcs_spec C hC𝒞).2.1 e heC
        dsimp only at heq; rw [heq] at hnd; exact hnd rfl⟩ }
  have hG'_edges : G'.edgeFinset = E_simple := by
    ext e; rw [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with | _ u v => rfl
  -- For each `e ∈ G'.edgeFinset`, extract its unique realizing circle `circ' e ∈ 𝒞`!
  have hex_circ : ∀ e ∈ G'.edgeFinset, ∃ C ∈ 𝒞, e ∈ E_of C := by
    intro e he
    rw [hG'_edges] at he
    rcases Finset.mem_image.mp he with ⟨⟨C, e'⟩, hCe, heq⟩
    dsimp only at heq; subst heq
    exact ⟨C, (h𝒜_mem (C, e')).mp (Finset.mem_filter.mp hCe).1⟩
  let circ' : ∀ e ∈ G'.edgeFinset, Circle2 := fun e he => (hex_circ e he).choose
  have hcirc'_mem : ∀ e (he : e ∈ G'.edgeFinset), circ' e he ∈ 𝒞 := fun e he => (hex_circ e he).choose_spec.1
  have hcirc'_edge : ∀ e (he : e ∈ G'.edgeFinset), e ∈ E_of (circ' e he) := fun e he => (hex_circ e he).choose_spec.2
  -- Apply `circular_arc_simple_crossing_lemma` to `G'`!
  have hcr := circular_arc_simple_crossing_lemma Q G' 𝒞 circ' hcirc'_mem
    (fun e he => a_of (circ' e he) e) (fun e he => b_of (circ' e he) e)
    (fun e he => ((harcs_spec (circ' e he) (hcirc'_mem e he)).2.2.1 e (hcirc'_edge e he)).1)
    (fun e he => ((harcs_spec (circ' e he) (hcirc'_mem e he)).2.2.1 e (hcirc'_edge e he)).2)
    (fun e he => (harcs_spec (circ' e he) (hcirc'_mem e he)).2.2.2.1 e (hcirc'_edge e he))
    (fun e he => (harcs_spec (circ' e he) (hcirc'_mem e he)).2.2.2.2.1 e (hcirc'_edge e he))
    (fun e₁ h1 e₂ h2 hne hCeq => by
      have hdisj := (harcs_spec (circ' e₁ h1) (hcirc'_mem e₁ h1)).2.2.2.2.2
        e₁ (hcirc'_edge e₁ h1) e₂ (hCeq ▸ hcirc'_edge e₂ h2) hne
      simpa only [hCeq] using hdisj)
  -- Derive final algebraic contradiction from `((1/2) m n)³ ≤ 64 n² (m t)² + 64 n³`!
  rw [hG'_edges, hE_card] at hcr
  have h𝒞_r : (𝒞.card : ℝ) ≤ (m : ℝ) * (t : ℝ) := by exact_mod_cast h𝒞_card
  have hcub : ((1 / 2 : ℝ) * (m : ℝ) * (n : ℝ)) ^ 3 ≤ (𝒜_simple.card : ℝ) ^ 3 :=
    pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m)) (Nat.cast_nonneg n)) hsimple_ge 3
  have h𝒞2 : (𝒞.card : ℝ) ^ 2 ≤ ((m : ℝ) * (t : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h𝒞_r 2
  have hmain : ((1 / 2 : ℝ) * (m : ℝ) * (n : ℝ)) ^ 3 ≤
      64 * (n : ℝ) ^ 2 * ((m : ℝ) * (t : ℝ)) ^ 2 + 64 * (n : ℝ) ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left h𝒞2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) (sq_nonneg (n : ℝ)))
    linarith only [hcub, hcr, hmul]
  have hm_ge128 : (128 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_small
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (pow_pos (by omega : 0 < m) 3) hmn)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_ge128]
  have h64n3 : 64 * (n : ℝ) ^ 3 ≤ (1 / 16 : ℝ) * (m : ℝ) ^ 3 * (n : ℝ) ^ 3 := by
    have h1 : (1024 : ℝ) ≤ (m : ℝ) ^ 3 := by
      have hm2 : (128 : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_ge128]
      nlinarith only [hm_ge128, hm2]
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (pow_pos hn_pos 3))
    linarith only [hmul]
  have ht2_ge : (1 / 16 : ℝ) * (m : ℝ) ^ 3 * (n : ℝ) ^ 3 ≤ 64 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * (t : ℝ) ^ 2 := by
    have hpow1 : ((1 / 2 : ℝ) * (m : ℝ) * (n : ℝ)) ^ 3 = (1 / 8 : ℝ) * (m : ℝ) ^ 3 * (n : ℝ) ^ 3 := by ring
    have hpow2 : 64 * (n : ℝ) ^ 2 * ((m : ℝ) * (t : ℝ)) ^ 2 = 64 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * (t : ℝ) ^ 2 := by ring
    linarith only [hmain, h64n3, hpow1, hpow2]
  have hsq_lt : (t : ℝ) ^ 2 < ((1 / 24000 : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ))) ^ 2 := by
    nlinarith only [ht_lt, Nat.cast_nonneg (α := ℝ) t, Real.sqrt_nonneg ((m : ℝ) * (n : ℝ))]
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n))] at hsq_lt
  have hmul := mul_lt_mul_of_pos_left hsq_lt
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 64) (pow_pos hn_pos 2)) (pow_pos hm_pos 2))
  have hring : 64 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * ((1 / 24000 : ℝ) ^ 2 * ((m : ℝ) * (n : ℝ))) =
      (64 / 24000 ^ 2 : ℝ) * ((m : ℝ) ^ 3 * (n : ℝ) ^ 3) := by ring
  have hmn3_pos : (0 : ℝ) < (m : ℝ) ^ 3 * (n : ℝ) ^ 3 := mul_pos (pow_pos hm_pos 3) (pow_pos hn_pos 3)
  linarith only [ht2_ge, hmul, hring, hmn3_pos]

/-- **Mathialagan's Bipartite Distinct Distances Theorem (`[Ma21]`):**
There exists an absolute constant `c > 0` (`c = 1 / 24000`) such that for all finite sets
`P, Q ⊂ ℝ²` with `2 ≤ |P|` and `|P|³ ≤ |Q|`, the number of distinct Euclidean distances between
`P` and `Q` is at least `c * √(|P| * |Q|)`. -/
theorem mathialagan_bipartite_distances :
    ∃ c : ℝ, 0 < c ∧ ∀ (P Q : Finset P2),
      2 ≤ P.card → P.card ^ 3 ≤ Q.card →
      c * Real.sqrt ((P.card : ℝ) * (Q.card : ℝ)) ≤ (bipartiteDistCount P Q : ℝ) := by
  obtain ⟨c, hc, hper⟩ := mathialagan_bipartite_distances_per_point
  refine ⟨c, hc, fun P Q hm hmn => ?_⟩
  obtain ⟨p, hp, hdist⟩ := hper P Q hm hmn
  exact hdist.trans (by exact_mod_cast distCountFrom_le_bipartiteDistCount hp)

/-! ## Part 4: Elekes's Circle-Grid Construction & Full Resolution of Erdős Problem #652 -/

/-- **Elekes's Circle-Grid Construction (`[El99]`, `[Ma21]` Prop. 3.1):**
For all `m, n : ℕ` with `2 ≤ m` and `m³ ≤ n`, there exist disjoint finite sets `P, Q ⊂ ℝ²` with
`|P| = m`, `|Q| = n`, and `bipartiteDistCount P Q ≤ 6 * √(m * n)`. -/
theorem elekes_circle_grid :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 2 ≤ m → m ^ 3 ≤ n →
      ∃ P Q : Finset P2, Disjoint P Q ∧ P.card = m ∧ Q.card = n ∧
        (bipartiteDistCount P Q : ℝ) ≤ C * Real.sqrt ((m : ℝ) * (n : ℝ)) := by
  classical
  refine ⟨6, by norm_num, ?_⟩
  intro m n hm hmn
  set s : ℕ := Nat.sqrt (n / m) + 1
  have hm_pos : 0 < m := by omega
  have hdiv_ge : m ^ 2 ≤ n / m := by
    rw [Nat.le_div_iff_mul_le hm_pos]; nlinarith
  have hsqrt_ge : m ≤ Nat.sqrt (n / m) := by
    rw [Nat.le_sqrt]; nlinarith
  have hs_gt_m : m < s := by dsimp [s]; omega
  have hs2_gt : n / m < s ^ 2 := by
    dsimp [s]; exact Nat.lt_succ_sqrt' (n / m)
  have hms2_ge : n ≤ m * s ^ 2 := by
    have h1 : n / m + 1 ≤ s ^ 2 := hs2_gt
    have h2 : n < m * (n / m + 1) := Nat.lt_mul_div_succ n hm_pos
    nlinarith
  let P : Finset P2 := (Finset.Icc 1 m).image (fun a : ℕ => ((a : ℝ), (0 : ℝ)))
  have hP_card : P.card = m := by
    dsimp [P]
    rw [Finset.card_image_of_injective _ (fun a b h => Nat.cast_injective (congrArg Prod.fst h)),
      Nat.card_Icc]; omega
  let idxSet : Finset (ℕ × ℕ) := (Finset.Icc 1 s) ×ˢ (Finset.Icc 1 (m * s))
  let ptOf : ℕ × ℕ → P2 := fun ik => ((ik.1 : ℝ), Real.sqrt ((s ^ 2 - ik.1 ^ 2 + ik.2 : ℕ) : ℝ))
  let Q_full : Finset P2 := idxSet.image ptOf
  have hpt_inj : Set.InjOn ptOf idxSet := by
    rintro ⟨i₁, k₁⟩ h1 ⟨i₂, k₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at h1 h2
    have hi : i₁ = i₂ := Nat.cast_injective (congrArg Prod.fst heq)
    subst hi
    have hy : Real.sqrt ((s ^ 2 - i₁ ^ 2 + k₁ : ℕ) : ℝ) = Real.sqrt ((s ^ 2 - i₁ ^ 2 + k₂ : ℕ) : ℝ) :=
      congrArg Prod.snd heq
    have hnat_eq : s ^ 2 - i₁ ^ 2 + k₁ = s ^ 2 - i₁ ^ 2 + k₂ :=
      Nat.cast_injective ((Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp hy)
    exact Prod.ext rfl (by omega)
  have hQfull_card : Q_full.card = m * s ^ 2 := by
    dsimp [Q_full]
    rw [Finset.card_image_of_injOn hpt_inj, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    simp only [Nat.add_sub_cancel]; ring
  obtain ⟨Q, hQ_sub, hQ_card⟩ := Finset.exists_subset_card_eq (hQfull_card.symm ▸ hms2_ge)
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro p hpP hpQ
    rcases Finset.mem_image.mp hpP with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp (hQ_sub hpQ) with ⟨⟨i, k⟩, hik, heq⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hik
    have hy : (0 : ℝ) = Real.sqrt ((s ^ 2 - i ^ 2 + k : ℕ) : ℝ) := (congrArg Prod.snd heq).symm
    have hpos : (0 : ℝ) < ((s ^ 2 - i ^ 2 + k : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < s ^ 2 - i ^ 2 + k by omega)
    linarith [Real.sqrt_pos.mpr hpos]
  refine ⟨P, Q, hdisj, hP_card, hQ_card, ?_⟩
  set lo : ℕ := (s - m) ^ 2 + 1
  set hi : ℕ := m ^ 2 + s ^ 2 + m * s
  have hdist_sub : (P ×ˢ Q).image (fun pq => distSq2 pq.1 pq.2) ⊆
      (Finset.Icc lo hi).image (fun t : ℕ => (t : ℝ)) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨⟨p, q⟩, hpq, rfl⟩
    rcases Finset.mem_product.mp hpq with ⟨hpP, hpQ⟩
    rcases Finset.mem_image.mp hpP with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (hQ_sub hpQ) with ⟨⟨i, k⟩, hik, rfl⟩
    rw [Finset.mem_Icc] at ha
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hik
    have hi2_le : i ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hik.1.2 2
    have hsq_eq : distSq2 ((a : ℝ), (0 : ℝ)) (ptOf (i, k)) =
        ((((a : ℤ) - (i : ℤ)) ^ 2 + ((s ^ 2 - i ^ 2 + k : ℕ) : ℤ) : ℤ) : ℝ) := by
      unfold distSq2 normSq2 sub2 ptOf
      dsimp only
      rw [zero_sub, neg_sq, Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast; ring
    set tZ : ℤ := ((a : ℤ) - (i : ℤ)) ^ 2 + ((s ^ 2 - i ^ 2 + k : ℕ) : ℤ)
    have htZ_eq : tZ = (a : ℤ) ^ 2 - 2 * (a : ℤ) * (i : ℤ) + (s : ℤ) ^ 2 + (k : ℤ) := by
      dsimp [tZ]
      have hsub : ((s ^ 2 - i ^ 2 : ℕ) : ℤ) = (s : ℤ) ^ 2 - (i : ℤ) ^ 2 := by
        rw [Nat.cast_sub hi2_le]; push_cast; ring
      linarith
    have hlo_le : (lo : ℤ) ≤ tZ := by
      have hlo_z : (lo : ℤ) = (s : ℤ) ^ 2 - 2 * (m : ℤ) * (s : ℤ) + (m : ℤ) ^ 2 + 1 := by
        change (((s - m) ^ 2 + 1 : ℕ) : ℤ) = _
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub (le_of_lt hs_gt_m)]; ring
      rw [hlo_z, htZ_eq]
      have ha_le : (a : ℤ) ≤ (m : ℤ) := by exact_mod_cast ha.2
      have hi_le : (i : ℤ) ≤ (s : ℤ) := by exact_mod_cast hik.1.2
      have hk_ge : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hik.2.1
      have ha_nn : (0 : ℤ) ≤ (a : ℤ) := by omega
      have hms_le : (m : ℤ) ≤ (s : ℤ) := by omega
      have h1 : (m : ℤ) - (s : ℤ) ≤ 0 := by omega
      have h2 : (a : ℤ) - (s : ℤ) ≤ (m : ℤ) - (s : ℤ) := by omega
      have hsq_ge : ((m : ℤ) - (s : ℤ)) ^ 2 ≤ ((a : ℤ) - (s : ℤ)) ^ 2 := by nlinarith only [h1, h2]
      have hais : (a : ℤ) * (i : ℤ) ≤ (a : ℤ) * (s : ℤ) := mul_le_mul_of_nonneg_left hi_le ha_nn
      linarith only [hsq_ge, hais, hk_ge]
    have hhi_ge : tZ ≤ (hi : ℤ) := by
      have hhi_z : (hi : ℤ) = (m : ℤ) ^ 2 + (s : ℤ) ^ 2 + (m : ℤ) * (s : ℤ) := by
        change ((m ^ 2 + s ^ 2 + m * s : ℕ) : ℤ) = _; push_cast; ring
      rw [hhi_z, htZ_eq]
      have ha_le : (a : ℤ) ≤ (m : ℤ) := by exact_mod_cast ha.2
      have hi_ge : (1 : ℤ) ≤ (i : ℤ) := by exact_mod_cast hik.1.1
      have hk_le : (k : ℤ) ≤ (m : ℤ) * (s : ℤ) := by exact_mod_cast hik.2.2
      have ha_ge : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha.1
      have ha2 : (a : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith only [ha_ge, ha_le]
      have hai : (0 : ℤ) ≤ (a : ℤ) * (i : ℤ) := by nlinarith only [ha_ge, hi_ge]
      linarith only [ha2, hai, hk_le]
    have htZ_nn : 0 ≤ tZ := le_trans (Int.natCast_nonneg lo) hlo_le
    refine Finset.mem_image.mpr ⟨tZ.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [hsq_eq]
    have : (tZ.toNat : ℤ) = tZ := Int.toNat_of_nonneg htZ_nn
    exact_mod_cast this
  have hcard_le : bipartiteDistCount P Q ≤ 3 * m * s := by
    rw [bipartiteDistCount_eq_distSq]
    have h1 := Finset.card_le_card hdist_sub
    have h2 : ((Finset.Icc lo hi).image (fun t : ℕ => (t : ℝ))).card ≤ hi + 1 - lo := by
      exact (Finset.card_image_le).trans (by rw [Nat.card_Icc])
    have h3 : hi + 1 - lo ≤ 3 * m * s := by
      have hlo_eq : (lo : ℤ) = (s : ℤ) ^ 2 - 2 * (m : ℤ) * (s : ℤ) + (m : ℤ) ^ 2 + 1 := by
        change (((s - m) ^ 2 + 1 : ℕ) : ℤ) = _
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub (le_of_lt hs_gt_m)]; ring
      have hhi_eq : (hi : ℤ) = (m : ℤ) ^ 2 + (s : ℤ) ^ 2 + (m : ℤ) * (s : ℤ) := by
        change ((m ^ 2 + s ^ 2 + m * s : ℕ) : ℤ) = _; push_cast; ring
      have hms_nn : (0 : ℤ) ≤ (m : ℤ) * (s : ℤ) := by positivity
      zify [show lo ≤ hi + 1 by
        have : (lo : ℤ) ≤ (hi : ℤ) + 1 := by rw [hlo_eq, hhi_eq]; linarith only [hms_nn]
        omega]
      rw [hlo_eq, hhi_eq]; linarith only [hms_nn]
    omega
  have hs_le : (s : ℝ) ≤ 2 * Real.sqrt ((n : ℝ) / (m : ℝ)) := by
    have hsq_le : (Nat.sqrt (n / m) : ℝ) ≤ Real.sqrt ((n : ℝ) / (m : ℝ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
      have h1 : (Nat.sqrt (n / m)) ^ 2 ≤ n / m := by rw [sq]; exact Nat.sqrt_le (n / m)
      have h2 : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hm_pos : (0 : ℝ) < m)]
        exact_mod_cast Nat.div_mul_le_self n m
      have h1r : ((Nat.sqrt (n / m) : ℝ)) ^ 2 ≤ ((n / m : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hge1 : (1 : ℝ) ≤ (Nat.sqrt (n / m) : ℝ) := by exact_mod_cast (show 1 ≤ Nat.sqrt (n / m) by omega)
    have hs_r : (s : ℝ) = (Nat.sqrt (n / m) : ℝ) + 1 := by dsimp [s]; push_cast; ring
    linarith
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcard_r : (bipartiteDistCount P Q : ℝ) ≤ 3 * (m : ℝ) * (s : ℝ) := by exact_mod_cast hcard_le
  have hmul_sqrt : (m : ℝ) * Real.sqrt ((n : ℝ) / (m : ℝ)) = Real.sqrt ((m : ℝ) * (n : ℝ)) := by
    rw [Real.sqrt_div hn_nn, Real.sqrt_mul hm_nn]
    have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast hm_pos))
    calc (m : ℝ) * (Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ))
        = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * (Real.sqrt (n : ℝ) / Real.sqrt (m : ℝ)) := by
            rw [Real.mul_self_sqrt hm_nn]
      _ = Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ) := by field_simp [hsqrt_ne]
  calc (bipartiteDistCount P Q : ℝ)
      ≤ 3 * (m : ℝ) * (s : ℝ) := hcard_r
    _ ≤ 3 * (m : ℝ) * (2 * Real.sqrt ((n : ℝ) / (m : ℝ))) := by
        have := mul_le_mul_of_nonneg_left hs_le (show 0 ≤ 3 * (m : ℝ) by positivity)
        linarith
    _ = 6 * ((m : ℝ) * Real.sqrt ((n : ℝ) / (m : ℝ))) := by ring
    _ = 6 * Real.sqrt ((m : ℝ) * (n : ℝ)) := by rw [hmul_sqrt]

open Classical in
/-- **Erdős Problem #652 (`JSP-000528`, Mathialagan 2021 `[Ma21]` + Elekes `[El99]`):**
Let `α_k` be the least constant such that for sufficiently large `n`, every `n`-point set `X ⊂ ℝ²`
has at most `k - 1` points determining `< α_k √n` distinct distances to `X`. Then `α_k = Θ(√k)`
(in particular `α_k → ∞` as `k → ∞`):
1. **Quantitative lower bound:** `∃ c > 0`, for all `k ≥ 2`, `n ≥ 2 k³`, and `X ⊂ ℝ²` with `|X| = n`,
   fewer than `k` points `p ∈ X` satisfy `distCountFrom p X < c √(k n)`.
2. **Qualitative answer (`α_k → ∞`):** for every `M > 0`, there exists `k₀` such that for all `k ≥ k₀`,
   `n ≥ 2 k³`, and `X ⊂ ℝ²` with `|X| = n`, fewer than `k` points `p ∈ X` satisfy
   `distCountFrom p X < M √n`.
3. **Matching upper bound:** `∃ C > 0`, for all `k ≥ 2` and `n ≥ 2 k³`, there exists `X ⊂ ℝ²` with
   `|X| = n` having at least `k` points `p ∈ X` satisfying `distCountFrom p X ≤ C √(k n)`. -/
theorem erdos_652 :
    (∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ), 2 ≤ k → 2 * k ^ 3 ≤ n → ∀ (X : Finset P2), X.card = n →
      (X.filter (fun p => (distCountFrom p X : ℝ) < c * Real.sqrt ((k : ℝ) * (n : ℝ)))).card < k) ∧
    (∀ M : ℝ, 0 < M → ∃ k₀ : ℕ, ∀ (k n : ℕ), k₀ ≤ k → 2 * k ^ 3 ≤ n → ∀ (X : Finset P2), X.card = n →
      (X.filter (fun p => (distCountFrom p X : ℝ) < M * Real.sqrt (n : ℝ))).card < k) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ), 2 ≤ k → 2 * k ^ 3 ≤ n →
      ∃ (X : Finset P2), X.card = n ∧
        k ≤ (X.filter (fun p => (distCountFrom p X : ℝ) ≤ C * Real.sqrt ((k : ℝ) * (n : ℝ)))).card) := by
  classical
  obtain ⟨c, hc, hper⟩ := mathialagan_bipartite_distances_per_point
  obtain ⟨C, hC, helekes⟩ := elekes_circle_grid
  have hquant : ∀ (k n : ℕ), 2 ≤ k → 2 * k ^ 3 ≤ n → ∀ (X : Finset P2), X.card = n →
      (X.filter (fun p => (distCountFrom p X : ℝ) < (c / 2) * Real.sqrt ((k : ℝ) * (n : ℝ)))).card < k := by
    intro k n hk hkn X hX
    by_contra hge
    push Not at hge
    obtain ⟨P, hP_sub, hP_card⟩ := Finset.exists_subset_card_eq hge
    let Q := X \ P
    have hP_subX : P ⊆ X := hP_sub.trans (Finset.filter_subset _ _)
    have hQ_card : Q.card = n - k := by
      dsimp [Q]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hP_subX, hX, hP_card]
    have hk_le_k3 : k ≤ k ^ 3 := by
      have h1 : 1 ≤ k * k := by nlinarith
      calc k = k * 1 := by ring
        _ ≤ k * (k * k) := Nat.mul_le_mul_left k h1
        _ = k ^ 3 := by ring
    have hQ_ge_k3 : P.card ^ 3 ≤ Q.card := by rw [hP_card, hQ_card]; omega
    obtain ⟨p, hpP, hdist⟩ := hper P Q (by omega) hQ_ge_k3
    have hp_lt : (distCountFrom p X : ℝ) < (c / 2) * Real.sqrt ((k : ℝ) * (n : ℝ)) :=
      (Finset.mem_filter.mp (hP_sub hpP)).2
    have hmono : (distCountFrom p Q : ℝ) ≤ (distCountFrom p X : ℝ) := by
      exact_mod_cast distCountFrom_mono (Finset.sdiff_subset : Q ⊆ X)
    have hQ_ge_half : (n : ℝ) / 2 ≤ (Q.card : ℝ) := by
      rw [hQ_card]
      have hkn' : k ≤ n := by omega
      have h2k : 2 * k ≤ n := by omega
      have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn'
      have h2kr : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
      linarith
    have hsqrt_ge : (1 / 2 : ℝ) * Real.sqrt ((k : ℝ) * (n : ℝ)) ≤ Real.sqrt ((P.card : ℝ) * (Q.card : ℝ)) := by
      rw [hP_card]
      have hsq : ((1 / 2 : ℝ) * Real.sqrt ((k : ℝ) * (n : ℝ))) ^ 2 ≤ (Real.sqrt ((k : ℝ) * (Q.card : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      nlinarith [Real.sqrt_nonneg ((k : ℝ) * (n : ℝ)), Real.sqrt_nonneg ((k : ℝ) * (Q.card : ℝ))]
    have h1 : (c / 2) * Real.sqrt ((k : ℝ) * (n : ℝ)) ≤ c * Real.sqrt ((P.card : ℝ) * (Q.card : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hsqrt_ge (le_of_lt hc); linarith
    linarith
  refine ⟨⟨c / 2, by linarith, hquant⟩, ?_, ?_⟩
  · -- Qualitative `α_k → ∞`
    intro M hM
    refine ⟨max 2 (Nat.ceil ((2 * M / c) ^ 2) + 1), ?_⟩
    intro k n hk hkn X hX
    have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
    have hq := hquant k n hk2 hkn X hX
    have hM_le : M * Real.sqrt (n : ℝ) ≤ (c / 2) * Real.sqrt ((k : ℝ) * (n : ℝ)) := by
      have hk_gt : (2 * M / c) ^ 2 < (k : ℝ) := by
        have h1 : Nat.ceil ((2 * M / c) ^ 2) + 1 ≤ k := le_trans (le_max_right _ _) hk
        have h2 : (2 * M / c) ^ 2 ≤ (Nat.ceil ((2 * M / c) ^ 2) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil ((2 * M / c) ^ 2) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
        linarith
      have hsqrt_k : 2 * M / c ≤ Real.sqrt (k : ℝ) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg k)]; exact le_of_lt hk_gt
      have hMc : M ≤ (c / 2) * Real.sqrt (k : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hsqrt_k (show (0 : ℝ) ≤ c / 2 by linarith)
        have hsimp : (c / 2) * (2 * M / c) = M := by field_simp [ne_of_gt hc]
        linarith
      rw [Real.sqrt_mul (Nat.cast_nonneg k)]
      have := mul_le_mul_of_nonneg_right hMc (Real.sqrt_nonneg (n : ℝ))
      linarith
    have hsub : X.filter (fun p => (distCountFrom p X : ℝ) < M * Real.sqrt (n : ℝ)) ⊆
        X.filter (fun p => (distCountFrom p X : ℝ) < (c / 2) * Real.sqrt ((k : ℝ) * (n : ℝ))) := by
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, lt_of_lt_of_le hp.2 hM_le⟩
    exact lt_of_le_of_lt (Finset.card_le_card hsub) hq
  · -- Matching upper bound from `elekes_circle_grid`!
    refine ⟨C + 1, by linarith, ?_⟩
    intro k n hk hkn
    have hk_le_k3 : k ≤ k ^ 3 := by
      have h1 : 1 ≤ k * k := by nlinarith
      calc k = k * 1 := by ring
        _ ≤ k * (k * k) := Nat.mul_le_mul_left k h1
        _ = k ^ 3 := by ring
    have hnk_ge : k ^ 3 ≤ n - k := by omega
    obtain ⟨P, Q, hdisj, hP_card, hQ_card, hdist⟩ := helekes k (n - k) hk hnk_ge
    let X := P ∪ Q
    have hX_card : X.card = n := by
      rw [Finset.card_union_of_disjoint hdisj, hP_card, hQ_card]; omega
    refine ⟨X, hX_card, ?_⟩
    have hP_sub : P ⊆ X.filter (fun p => (distCountFrom p X : ℝ) ≤ (C + 1) * Real.sqrt ((k : ℝ) * (n : ℝ))) := by
      intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_left Q hp, ?_⟩
      have hu : distCountFrom p X ≤ distCountFrom p P + distCountFrom p Q := distCountFrom_union_le p P Q
      have h1 : distCountFrom p P ≤ k := hP_card ▸ distCountFrom_le_card p P
      have h2 : distCountFrom p Q ≤ bipartiteDistCount P Q := distCountFrom_le_bipartiteDistCount hp
      have hu_r : (distCountFrom p X : ℝ) ≤ (k : ℝ) + (bipartiteDistCount P Q : ℝ) := by
        exact_mod_cast (hu.trans (Nat.add_le_add h1 h2))
      have hnk_le : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k
      have hsqrt_le : Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) ≤ Real.sqrt ((k : ℝ) * (n : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hnk_le (Nat.cast_nonneg k))
      have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt ((k : ℝ) * (n : ℝ)) := by
        rw [Real.le_sqrt (Nat.cast_nonneg k) (by positivity)]
        have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show k ≤ n by omega)
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hC_bound : C * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) ≤ C * Real.sqrt ((k : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hC)
      linarith
    calc k = P.card := hP_card.symm
      _ ≤ _ := Finset.card_le_card hP_sub

end JSP000528
