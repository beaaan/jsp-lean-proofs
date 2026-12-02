import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# JSP-000769 / Erdős Problem #926: Extremal Number of `H_k`

For `k ≥ 2`, let `H_k` be the graph on `1 + k + C(k, 2)` vertices consisting of:
- a center vertex `x`,
- `k` neighbors `y_1, ..., y_k` of `x`, and
- `C(k, 2)` subdivision vertices `z_{i,j}` (`1 ≤ i < j ≤ k`), each adjacent to `y_i` and `y_j`.

Erdős (1969, 1971, 1974, 1993) conjectured `ex(n; H_k) ≪_k n^{3/2}`, which was proved by
Füredi (1991, `ex(n; H_k) ≪ (kn)^{3/2}`) and sharpened by Alon–Krivelevich–Sudakov (2003).

In this file we prove BOTH:
1. `erdos_926_upper_bound_explicit` & `erdos_926_upper_bound`: For every `k ≥ 2` and every
   `H_k`-free graph `G` on `n` vertices, `e(G) ≤ (k * n)^{3/2}` (matching Füredi's `(kn)^{3/2}`
   bound via a clean deterministic neighborhood-counting + Turán + Cauchy–Schwarz proof).
2. `erdos_926_lower_bound`: For every `k ≥ 2` and every `n ≥ 4`, there exists an `H_k`-free
   graph `G` on `n` vertices with `e(G) ≥ (1 / 32) * n^{3/2}` (via the `C_4`-free finite-field
   graph on `ZMod p × ZMod p` with `x₁ * x₂ = y₁ + y₂` and Bertrand's postulate).
-/

namespace JSP000769

open Finset SimpleGraph

/-- Vertex type of the graph `H_k` in Erdős Problem #926:
    an apex `x`, `k` branch vertices `y_i`, and `C(k, 2)` subdivision vertices `z_{i,j}` (`i < j`). -/
inductive HKVertex (k : ℕ) : Type
  | apex : HKVertex k
  | branch : Fin k → HKVertex k
  | subdiv : (i j : Fin k) → i < j → HKVertex k
  deriving DecidableEq

/-- The graph `H_k` of Erdős Problem #926: `apex` is adjacent to every `branch i`,
    and `subdiv i j hij` is adjacent to `branch i` and `branch j`. -/
def HKGraph (k : ℕ) : SimpleGraph (HKVertex k) where
  Adj u v :=
    match u, v with
    | .apex, .branch _ => True
    | .branch _, .apex => True
    | .branch r, .subdiv i j _ => r = i ∨ r = j
    | .subdiv i j _, .branch r => r = i ∨ r = j
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp_all⟩
  loopless := ⟨fun u => by cases u <;> simp⟩

section UpperBound

/-- Greedy construction of `H_k` from a vertex `x` and a `k`-element subset `Y ⊆ N_G(x)`
    such that every distinct pair in `Y` has at least `1 + k + k.choose 2` common neighbors in `G`. -/
private lemma exists_copy_of_good_clique {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n) (Y : Finset (Fin n)) (hY_card : Y.card = k)
    (hY_sub : Y ⊆ G.neighborFinset x)
    (hY_codeg : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v →
      1 + k + k.choose 2 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) :
    Nonempty (SimpleGraph.Copy (HKGraph k) G) := by
  classical
  have eY : Fin k ≃ Y := (Fintype.equivFinOfCardEq (by simp [hY_card])).symm
  let y : Fin k → Fin n := fun i => (eY i).1
  have hy_mem : ∀ i, y i ∈ Y := fun i => (eY i).2
  have hy_inj : Function.Injective y := fun i j h => eY.injective (Subtype.ext h)
  have hx_not_mem : x ∉ Y := fun hx => G.loopless.irrefl x (by simpa using hY_sub hx)
  let P := { p : Fin k × Fin k // p.1 < p.2 }
  have hP_card : Fintype.card P = k.choose 2 := by
    rw [Fintype.card_subtype]
    have hbij : (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)).card =
        ((Finset.univ : Finset (Fin k)).powersetCard 2).card := by
      refine Finset.card_bij (fun (p : Fin k × Fin k) _ => ({p.1, p.2} : Finset (Fin k))) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        simp [Finset.mem_powersetCard, Finset.card_pair (ne_of_lt hp)]
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [mem_filter, mem_univ, true_and] at hp₁ hp₂
        have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := by rw [← heq]; simp
        have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := by rw [← heq]; simp
        simp only [mem_insert, mem_singleton] at h1 h2
        ext <;> omega
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), by simp [hlt], rfl⟩
        · exact ⟨(b, a), by simp [hgt], by ext z; simp [or_comm]⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have eP : Fin (k.choose 2) ≃ P := (Fintype.equivFinOfCardEq hP_card).symm
  have hgreedy : ∀ m : ℕ, (hm : m ≤ k.choose 2) →
      ∃ z : Fin m → Fin n,
        Function.Injective z ∧
        (∀ t : Fin m, z t ∉ insert x Y) ∧
        (∀ t : Fin m,
          let p := eP ⟨t.1, lt_of_lt_of_le t.2 hm⟩
          z t ∈ G.neighborFinset (y p.1.1) ∩ G.neighborFinset (y p.1.2)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨z, hz_inj, hz_out, hz_adj⟩ := ih (Nat.le_of_succ_le hm)
      let p : P := eP ⟨m, hm⟩
      let used : Finset (Fin n) := insert x Y ∪ Finset.univ.image z
      have hused_card : used.card ≤ 1 + k + m := by
        calc used.card
            ≤ (insert x Y).card + (Finset.univ.image z).card := Finset.card_union_le _ _
          _ ≤ (1 + Y.card) + (Finset.univ : Finset (Fin m)).card := by
              gcongr
              · exact (Finset.card_insert_le x Y).trans (by omega)
              · exact Finset.card_image_le
          _ = 1 + k + m := by simp [hY_card]
      have hcand : 1 + k + k.choose 2 ≤
          (G.neighborFinset (y p.1.1) ∩ G.neighborFinset (y p.1.2)).card :=
        hY_codeg _ (hy_mem p.1.1) _ (hy_mem p.1.2) (fun heq => ne_of_lt p.2 (hy_inj heq))
      have hdiff_pos : 0 < ((G.neighborFinset (y p.1.1) ∩ G.neighborFinset (y p.1.2)) \ used).card := by
        have h1 := Finset.card_sdiff_add_card_inter
          (G.neighborFinset (y p.1.1) ∩ G.neighborFinset (y p.1.2)) used
        have h2 : ((G.neighborFinset (y p.1.1) ∩ G.neighborFinset (y p.1.2)) ∩ used).card ≤ used.card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hdiff_pos
      rw [Finset.mem_sdiff] at hw
      have hw_not_ins : w ∉ insert x Y := fun h => hw.2 (Finset.mem_union_left _ h)
      have hw_not_z : ∀ t : Fin m, z t ≠ w := fun t ht =>
        hw.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩))
      refine ⟨Fin.snoc z w, ?_, ?_, ?_⟩
      · intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
        · intro _; rfl
        · intro hab
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd hab.symm (hw_not_z b')
        · intro hab
          rw [Fin.snoc_castSucc, Fin.snoc_last] at hab
          exact absurd hab (hw_not_z a')
        · intro hab
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
          exact congrArg Fin.castSucc (hz_inj hab)
      · intro t
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · simpa using hw_not_ins
        · simpa using hz_out t'
      · intro t
        refine Fin.lastCases ?_ (fun t' => ?_) t
        · simpa [p] using hw.1
        · simpa using hz_adj t'
  obtain ⟨z, hz_inj, hz_out, hz_adj⟩ := hgreedy (k.choose 2) le_rfl
  let fFun : HKVertex k → Fin n
    | .apex => x
    | .branch i => y i
    | .subdiv i j hij => z (eP.symm ⟨(i, j), hij⟩)
  have hf_inj : Function.Injective fFun := by
    intro u v huv
    cases u with
    | apex =>
      cases v with
      | apex => rfl
      | branch j =>
        change x = y j at huv
        exact absurd (huv ▸ hy_mem j) hx_not_mem
      | subdiv i j hij =>
        change x = z (eP.symm ⟨(i, j), hij⟩) at huv
        exact absurd (huv.symm ▸ Finset.mem_insert_self x Y) (hz_out (eP.symm ⟨(i, j), hij⟩))
    | branch i =>
      cases v with
      | apex =>
        change y i = x at huv
        exact absurd (huv.symm ▸ hy_mem i) hx_not_mem
      | branch j =>
        change y i = y j at huv
        exact congrArg HKVertex.branch (hy_inj huv)
      | subdiv a b hab =>
        change y i = z (eP.symm ⟨(a, b), hab⟩) at huv
        have hmem : y i ∈ insert x Y := Finset.mem_insert_of_mem (hy_mem i)
        exact absurd (huv ▸ hmem) (hz_out (eP.symm ⟨(a, b), hab⟩))
    | subdiv i j hij =>
      cases v with
      | apex =>
        change z (eP.symm ⟨(i, j), hij⟩) = x at huv
        exact absurd (huv ▸ Finset.mem_insert_self x Y) (hz_out (eP.symm ⟨(i, j), hij⟩))
      | branch r =>
        change z (eP.symm ⟨(i, j), hij⟩) = y r at huv
        have hmem : y r ∈ insert x Y := Finset.mem_insert_of_mem (hy_mem r)
        exact absurd (huv.symm ▸ hmem) (hz_out (eP.symm ⟨(i, j), hij⟩))
      | subdiv a b hab =>
        change z (eP.symm ⟨(i, j), hij⟩) = z (eP.symm ⟨(a, b), hab⟩) at huv
        have hp : (⟨(i, j), hij⟩ : P) = ⟨(a, b), hab⟩ := eP.symm.injective (hz_inj huv)
        have h1 : i = a := congrArg (fun q : P => q.1.1) hp
        have h2 : j = b := congrArg (fun q : P => q.1.2) hp
        subst h1; subst h2; rfl
  have hf_adj : ∀ {u v : HKVertex k}, (HKGraph k).Adj u v → G.Adj (fFun u) (fFun v) := by
    intro u v huv
    cases u with
    | apex =>
      cases v with
      | branch j =>
        simpa [fFun] using hY_sub (hy_mem j)
      | _ => simp [HKGraph] at huv
    | branch r =>
      cases v with
      | apex =>
        exact (by simpa [fFun] using hY_sub (hy_mem r) : G.Adj x (y r)).symm
      | subdiv i j hij =>
        simp only [HKGraph] at huv
        have hmem := hz_adj (eP.symm ⟨(i, j), hij⟩)
        simp only [mem_inter, mem_neighborFinset] at hmem
        have h1 : G.Adj (y i) (z (eP.symm ⟨(i, j), hij⟩)) := by
          simpa using hmem.1
        have h2 : G.Adj (y j) (z (eP.symm ⟨(i, j), hij⟩)) := by
          simpa using hmem.2
        rcases huv with rfl | rfl
        · exact h1
        · exact h2
      | _ => simp [HKGraph] at huv
    | subdiv i j hij =>
      cases v with
      | branch r =>
        simp only [HKGraph] at huv
        have hmem := hz_adj (eP.symm ⟨(i, j), hij⟩)
        simp only [mem_inter, mem_neighborFinset] at hmem
        have h1 : G.Adj (y i) (z (eP.symm ⟨(i, j), hij⟩)) := by
          simpa using hmem.1
        have h2 : G.Adj (y j) (z (eP.symm ⟨(i, j), hij⟩)) := by
          simpa using hmem.2
        rcases huv with rfl | rfl
        · exact h1.symm
        · exact h2.symm
      | _ => simp [HKGraph] at huv
  exact ⟨⟨⟨fFun, hf_adj⟩, hf_inj⟩⟩

/-- Cauchy–Schwarz inequality for a sum of natural numbers over `Fin n`. -/
private lemma sq_sum_le_card_mul_sum_sq {n : ℕ} (f : Fin n → ℕ) :
    (∑ x : Fin n, f x) ^ 2 ≤ n * ∑ x : Fin n, f x ^ 2 := by
  have h : (∑ x : Fin n, (f x : ℝ) * 1) ^ 2 ≤
      (∑ x : Fin n, (f x : ℝ) ^ 2) * (∑ _x : Fin n, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => (f x : ℝ)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have h' : ((∑ x : Fin n, f x) ^ 2 : ℝ) ≤ (n * ∑ x : Fin n, f x ^ 2 : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h'

/-- Main quadratic bound for `H_k`-free graphs (Füredi 1991 / Alon–Krivelevich–Sudakov 2003):
    summing Turán's theorem over the neighborhood good-pair graphs `goodGraph x` yields
    `4 * e^2 ≤ 2 * (k - 1) * n * e + (k - 1) * (1 + k + k.choose 2) * n^3`. -/
private lemma card_edges_quadratic_bound {n k : ℕ} (hk : 2 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree : IsEmpty (SimpleGraph.Copy (HKGraph k) G)) :
    4 * G.edgeFinset.card ^ 2 ≤
      2 * (k - 1) * n * G.edgeFinset.card + (k - 1) * (1 + k + k.choose 2) * n ^ 3 := by
  classical
  let M : ℕ := 1 + k + k.choose 2
  let badPairs (x : Fin n) : Finset (Fin n × Fin n) :=
    (G.neighborFinset x).offDiag.filter
      (fun p => (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card < M)
  -- Step 1: For every vertex `x`, the auxiliary graph of good pairs in `N_G(x)` is `K_k`-free.
  have hturan_x : ∀ x : Fin n,
      (G.neighborFinset x).card ^ 2 ≤
        (k - 1) * (G.neighborFinset x).card + (k - 1) * (badPairs x).card := by
    intro x
    let U := G.neighborFinset x
    let H : SimpleGraph U :=
      { Adj := fun u v => u ≠ v ∧ M ≤ (G.neighborFinset u.1 ∩ G.neighborFinset v.1).card
        symm := ⟨fun _ _ ⟨hne, hcard⟩ =>
          ⟨hne.symm, by simpa [Finset.inter_comm] using hcard⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    have hcf : H.CliqueFree k := by
      intro s hs
      have hY_card : (s.image Subtype.val).card = k := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, hs.card_eq]
      have hY_sub : s.image Subtype.val ⊆ G.neighborFinset x := by
        intro v hv
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
        exact u.2
      have hY_codeg : ∀ u ∈ s.image Subtype.val, ∀ v ∈ s.image Subtype.val, u ≠ v →
          M ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by
        intro u hu v hv huv
        obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
        have hne : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
        exact (hs.isClique hu' hv' hne).2
      exact hfree.false
        (exists_copy_of_good_clique G x (s.image Subtype.val) hY_card hY_sub hY_codeg).some
    have hcf' : H.CliqueFree ((k - 1) + 1) := by
      rwa [Nat.sub_add_cancel (by omega)]
    have hTuran1 : H.edgeFinset.card ≤ turanNumber U.card (k - 1) := by
      simpa [Fintype.card_coe] using hcf'.card_edgeFinset_le
    have hTuran2 : 2 * (k - 1) * turanNumber U.card (k - 1) ≤ (k - 2) * U.card ^ 2 := by
      have hsub : (k - 1) - 1 = k - 2 := by omega
      simpa [hsub] using (mul_turanNumber_le (n := U.card) (r := k - 1))
    have hTuran : 2 * (k - 1) * H.edgeFinset.card ≤ (k - 2) * U.card ^ 2 :=
      (Nat.mul_le_mul_left (2 * (k - 1)) hTuran1).trans hTuran2
    have hgood_plus_bad :
        2 * H.edgeFinset.card + (badPairs x).card = U.card * U.card - U.card := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := U.offDiag)
        (p := fun p => M ≤ (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card)
      have hnot : (U.offDiag.filter
          (fun p => ¬ M ≤ (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card)) = badPairs x := by
        ext p
        simp [badPairs, U]
      rw [hnot, Finset.offDiag_card] at hsplit
      have hgood : (U.offDiag.filter
          (fun p => M ≤ (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card)).card =
          2 * H.edgeFinset.card := by
        rw [← H.sum_degrees_eq_twice_card_edges]
        simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p hp =>
          ⟨⟨p.1, (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).1⟩,
           ⟨p.2, (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.1⟩⟩) ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_sigma]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [mem_neighborFinset]
          exact ⟨fun h => (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.2
            (congrArg Subtype.val h), (Finset.mem_filter.mp hp).2⟩
        · intro p₁ _ p₂ _ heq
          have h1 : p₁.1 = p₂.1 := congrArg (fun q : Σ _ : U, U => q.1.1) heq
          have h2 : p₁.2 = p₂.2 := congrArg (fun q : Σ _ : U, U => q.2.1) heq
          exact Prod.ext h1 h2
        · intro q hq
          rw [Finset.mem_sigma] at hq
          have hadj := (mem_neighborFinset H q.1 q.2).mp hq.2
          refine ⟨(q.1.1, q.2.1), ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_offDiag]
            exact ⟨⟨q.1.2, q.2.2, fun h => hadj.1 (Subtype.ext h)⟩, hadj.2⟩
          · cases q; rfl
      rw [← hgood]
      exact hsplit
    have hmul : (k - 1) * (2 * H.edgeFinset.card) ≤ (k - 2) * U.card ^ 2 := by
      have : (k - 1) * (2 * H.edgeFinset.card) = 2 * (k - 1) * H.edgeFinset.card := by ring
      rw [this]
      exact hTuran
    have hle : U.card ≤ U.card * U.card := Nat.le_mul_self U.card
    have hsq : U.card ^ 2 = U.card * U.card := sq U.card
    zify [hle, hsq] at hgood_plus_bad hmul ⊢
    have hk2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hk2, hk1] at hmul
    rw [hk1]
    nlinarith
  -- Step 2: Double-count `∑ x, (badPairs x).card ≤ M * n^2`.
  have hbad_sum : ∑ x : Fin n, (badPairs x).card ≤ M * n ^ 2 := by
    let badAll : Finset (Fin n × Fin n) :=
      (Finset.univ : Finset (Fin n)).offDiag.filter
        (fun p => (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card < M)
    have hswap : ∑ x : Fin n, (badPairs x).card =
        ∑ p ∈ badAll, (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card := by
      simp_rw [Finset.card_eq_sum_ones]
      calc ∑ x : Fin n, ∑ _p ∈ badPairs x, 1
          = ∑ x : Fin n, ∑ p ∈ badAll, if p ∈ badPairs x then 1 else 0 := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [← Finset.sum_filter]
              congr 1
              ext p
              simp only [Finset.mem_filter, badAll, badPairs, Finset.mem_offDiag,
                Finset.mem_univ, true_and, mem_neighborFinset]
              tauto
        _ = ∑ p ∈ badAll, ∑ x : Fin n, if p ∈ badPairs x then 1 else 0 := Finset.sum_comm
        _ = ∑ p ∈ badAll, ∑ _x ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2, 1 := by
              refine Finset.sum_congr rfl (fun p hp => ?_)
              rw [← Finset.sum_filter]
              congr 1
              ext x
              have hp_lt : (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card < M :=
                (Finset.mem_filter.mp hp).2
              have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, badPairs,
                Finset.mem_offDiag, Finset.mem_inter, mem_neighborFinset]
              constructor
              · rintro ⟨⟨h1, h2, _⟩, _⟩
                exact ⟨h1.symm, h2.symm⟩
              · rintro ⟨h1, h2⟩
                exact ⟨⟨h1.symm, h2.symm, hp_ne⟩, hp_lt⟩
    rw [hswap]
    calc ∑ p ∈ badAll, (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card
        ≤ ∑ _p ∈ badAll, M :=
          Finset.sum_le_sum (fun p hp => le_of_lt (Finset.mem_filter.mp hp).2)
      _ = badAll.card * M := by simp
      _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card * M :=
          Nat.mul_le_mul_right M (Finset.card_le_card (Finset.subset_univ _))
      _ = M * n ^ 2 := by simp [sq, mul_comm]
  -- Step 3: Sum `hturan_x` over all `x : Fin n`, multiply by `n`, and apply Cauchy–Schwarz.
  have hsum_deg : ∑ x : Fin n, (G.neighborFinset x).card = 2 * G.edgeFinset.card := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using G.sum_degrees_eq_twice_card_edges
  have hsum_sq : ∑ x : Fin n, (G.neighborFinset x).card ^ 2 ≤
      (k - 1) * (2 * G.edgeFinset.card) + (k - 1) * (M * n ^ 2) := by
    calc ∑ x : Fin n, (G.neighborFinset x).card ^ 2
        ≤ ∑ x : Fin n, ((k - 1) * (G.neighborFinset x).card + (k - 1) * (badPairs x).card) :=
          Finset.sum_le_sum (fun x _ => hturan_x x)
      _ = (k - 1) * (∑ x : Fin n, (G.neighborFinset x).card) +
          (k - 1) * (∑ x : Fin n, (badPairs x).card) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (k - 1) * (2 * G.edgeFinset.card) + (k - 1) * (M * n ^ 2) := by
          rw [hsum_deg]
          gcongr
  have hcs := sq_sum_le_card_mul_sum_sq (fun x : Fin n => (G.neighborFinset x).card)
  rw [hsum_deg] at hcs
  have h4 : 4 * G.edgeFinset.card ^ 2 = (2 * G.edgeFinset.card) ^ 2 := by ring
  rw [h4]
  calc (2 * G.edgeFinset.card) ^ 2
      ≤ n * ∑ x : Fin n, (G.neighborFinset x).card ^ 2 := hcs
    _ ≤ n * ((k - 1) * (2 * G.edgeFinset.card) + (k - 1) * (M * n ^ 2)) :=
        Nat.mul_le_mul_left n hsum_sq
    _ = 2 * (k - 1) * n * G.edgeFinset.card + (k - 1) * M * n ^ 3 := by ring

/-- **Erdős Problem #926 (JSP-000769) — Upper Bound (Füredi 1991 / Alon–Krivelevich–Sudakov 2003):**
    For every `k ≥ 2`, every `H_k`-free graph `G` on `n` vertices has at most
    `(k : ℝ) ^ (3 / 2) * (n : ℝ) ^ (3 / 2)` edges. -/
theorem erdos_926_upper_bound_explicit (k : ℕ) (hk : 2 ≤ k) (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree : IsEmpty (SimpleGraph.Copy (HKGraph k) G)) :
    (G.edgeFinset.card : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  by_cases hn : n = 0
  · subst hn
    have hG : G = ⊥ := by ext u; exact u.elim0
    simp [hG]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hquad_nat := card_edges_quadratic_bound hk G hfree
  have hM_le : 1 + k + k.choose 2 ≤ k ^ 2 := by
    have hch : 2 * k.choose 2 = k * (k - 1) := Nat.choose_two_right k ▸
      Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    have hmul : k * (k - 1) + k = k * k := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    nlinarith
  have hquad_nat2 : 4 * G.edgeFinset.card ^ 2 ≤
      2 * k * n * G.edgeFinset.card + k ^ 3 * n ^ 3 := by
    have hk1 : k - 1 ≤ k := Nat.sub_le k 1
    have hterm1 : 2 * (k - 1) * n * G.edgeFinset.card ≤ 2 * k * n * G.edgeFinset.card := by
      gcongr
    have hterm2 : (k - 1) * (1 + k + k.choose 2) * n ^ 3 ≤ k ^ 3 * n ^ 3 := by
      have : (k - 1) * (1 + k + k.choose 2) ≤ k ^ 3 := by
        calc (k - 1) * (1 + k + k.choose 2)
            ≤ k * k ^ 2 := Nat.mul_le_mul hk1 hM_le
          _ = k ^ 3 := by ring
      exact Nat.mul_le_mul_right (n ^ 3) this
    omega
  have hquad : (4 : ℝ) * (G.edgeFinset.card : ℝ) ^ 2 ≤
      2 * (k : ℝ) * (n : ℝ) * (G.edgeFinset.card : ℝ) + (k : ℝ) ^ 3 * (n : ℝ) ^ 3 := by
    exact_mod_cast hquad_nat2
  set B : ℝ := (k : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2)
  have hB_nonneg : 0 ≤ B := by positivity
  have hB_sq : B ^ 2 = (k : ℝ) ^ 3 * (n : ℝ) ^ 3 := by
    dsimp only [B]
    rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_natCast ((n : ℝ) ^ _),
      ← Real.rpow_mul (le_of_lt hk_pos), ← Real.rpow_mul (le_of_lt hn_pos)]
    norm_num
  have hkn_le_B : (k : ℝ) * (n : ℝ) ≤ B := by
    have h1 : ((k : ℝ) * (n : ℝ)) ^ 2 ≤ B ^ 2 := by
      rw [hB_sq]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
      have hkn1 : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) := one_le_mul_of_one_le_of_one_le hk1 hn1
      have hsq : ((k : ℝ) * (n : ℝ)) ^ 2 * 1 ≤ ((k : ℝ) * (n : ℝ)) ^ 2 * ((k : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hkn1 (sq_nonneg _)
      linarith
    nlinarith [mul_nonneg (le_of_lt hk_pos) (le_of_lt hn_pos)]
  by_contra hgt
  push Not at hgt
  have he_pos : 0 < (G.edgeFinset.card : ℝ) := lt_of_le_of_lt hB_nonneg hgt
  nlinarith [hquad, hB_sq, hkn_le_B]

/-- **Erdős Problem #926 (JSP-000769) — Upper Bound (`ex(n; H_k) ≪_k n^{3/2}`):** -/
theorem erdos_926_upper_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsEmpty (SimpleGraph.Copy (HKGraph k) G) →
        (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2) :=
  ⟨(k : ℝ) ^ ((3 : ℝ) / 2), by positivity,
    fun n G _ hfree => erdos_926_upper_bound_explicit k hk n G hfree⟩

end UpperBound

section LowerBound

/-- The classic `C_4`-free finite-field graph on `ZMod p × ZMod p`:
    distinct vertices `(x₁, y₁)` and `(x₂, y₂)` are adjacent iff `x₁ * x₂ = y₁ + y₂`. -/
private def polarityGraph (p : ℕ) : SimpleGraph (ZMod p × ZMod p) where
  Adj u v := u ≠ v ∧ u.1 * v.1 = u.2 + v.2
  symm := ⟨fun _ _ ⟨hne, heq⟩ => ⟨hne.symm, by rw [mul_comm, add_comm]; exact heq⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance polarityGraphDecidable (p : ℕ) [NeZero p] :
    DecidableRel (polarityGraph p).Adj := by
  intro u v
  unfold polarityGraph
  infer_instance

/-- For any prime `p`, `polarityGraph p` has no 4-cycle (hence no copy of `H_k` for `k ≥ 2`). -/
private lemma polarityGraph_no_c4 (p : ℕ) [hp : Fact (Nat.Prime p)]
    {u₁ u₂ v₁ v₂ : ZMod p × ZMod p}
    (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂)
    (h11 : (polarityGraph p).Adj u₁ v₁) (h12 : (polarityGraph p).Adj u₁ v₂)
    (h21 : (polarityGraph p).Adj u₂ v₁) (h22 : (polarityGraph p).Adj u₂ v₂) : False := by
  have e11 : u₁.1 * v₁.1 = u₁.2 + v₁.2 := h11.2
  have e12 : u₁.1 * v₂.1 = u₁.2 + v₂.2 := h12.2
  have e21 : u₂.1 * v₁.1 = u₂.2 + v₁.2 := h21.2
  have e22 : u₂.1 * v₂.1 = u₂.2 + v₂.2 := h22.2
  have hprod : (u₁.1 - u₂.1) * (v₁.1 - v₂.1) = 0 := by
    calc (u₁.1 - u₂.1) * (v₁.1 - v₂.1)
        = (u₁.1 * v₁.1 - u₂.1 * v₁.1) - (u₁.1 * v₂.1 - u₂.1 * v₂.1) := by ring
      _ = ((u₁.2 + v₁.2) - (u₂.2 + v₁.2)) - ((u₁.2 + v₂.2) - (u₂.2 + v₂.2)) := by
          rw [e11, e21, e12, e22]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hprod with hu1 | hv1
  · have hfst : u₁.1 = u₂.1 := sub_eq_zero.mp hu1
    have hsnd : u₁.2 = u₂.2 := by
      have : u₁.2 + v₁.2 = u₂.2 + v₁.2 := by rw [← e11, ← e21, hfst]
      exact add_right_cancel this
    exact hu (Prod.ext hfst hsnd)
  · have hfst : v₁.1 = v₂.1 := sub_eq_zero.mp hv1
    have hsnd : v₁.2 = v₂.2 := by
      have : u₁.2 + v₁.2 = u₁.2 + v₂.2 := by rw [← e11, ← e12, hfst]
      exact add_left_cancel this
    exact hv (Prod.ext hfst hsnd)

/-- For any prime `p`, every vertex in `polarityGraph p` has degree at least `p - 1`. -/
private lemma polarityGraph_degree_ge (p : ℕ) [hp : Fact (Nat.Prime p)]
    (u : ZMod p × ZMod p) : p - 1 ≤ (polarityGraph p).degree u := by
  have hsub : (Finset.univ.erase u.1).image (fun x : ZMod p => (x, u.1 * x - u.2)) ⊆
      (polarityGraph p).neighborFinset u := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_erase] at hx
    rw [mem_neighborFinset]
    refine ⟨fun h => hx.1 (congrArg Prod.fst h).symm, ?_⟩
    ring
  have hinj : Function.Injective (fun x : ZMod p => (x, u.1 * x - u.2)) :=
    fun _ _ h => congrArg Prod.fst h
  calc p - 1
      = (Finset.univ.erase u.1 : Finset (ZMod p)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    _ = ((Finset.univ.erase u.1).image (fun x : ZMod p => (x, u.1 * x - u.2))).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((polarityGraph p).neighborFinset u).card := Finset.card_le_card hsub
    _ = (polarityGraph p).degree u := SimpleGraph.card_neighborFinset_eq_degree _ _

/-- **Erdős Problem #926 (JSP-000769) — Matching Lower Bound (`ex(n; H_k) ≫ n^{3/2}`):**
    For every `k ≥ 2` and every `n ≥ 4`, there exists an `H_k`-free graph on `n` vertices
    with at least `(1 / 32) * n^{3/2}` edges. -/
theorem erdos_926_lower_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 4 ≤ n →
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        IsEmpty (SimpleGraph.Copy (HKGraph k) G) ∧
        c * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (G.edgeFinset.card : ℝ) := by
  refine ⟨1 / 32, by norm_num, ?_⟩
  intro n hn
  let m : ℕ := Nat.sqrt n
  have hm_ge2 : 2 ≤ m := by
    rw [Nat.le_sqrt]
    omega
  have hm2_le : m * m ≤ n := Nat.sqrt_le n
  have hlt_succ : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
  have hp_fact : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp_le_m : p ≤ m := hp_le.trans (Nat.mul_div_le m 2)
  have hp_sq_le : p * p ≤ n := (Nat.mul_le_mul hp_le_m hp_le_m).trans hm2_le
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  let emb : ZMod p × ZMod p ↪ Fin n :=
    { toFun := fun u => ⟨u.1.val * p + u.2.val, by
        have h1 : u.1.val < p := u.1.val_lt
        have h2 : u.2.val < p := u.2.val_lt
        have hbound : u.1.val * p + u.2.val < p * p := by nlinarith
        exact lt_of_lt_of_le hbound hp_sq_le⟩
      inj' := by
        intro u v huv
        have hval : u.1.val * p + u.2.val = v.1.val * p + v.2.val := congrArg Fin.val huv
        have hu2 : u.2.val < p := u.2.val_lt
        have hv2 : v.2.val < p := v.2.val_lt
        have hp0 : 0 < p := hp_prime.pos
        have hq : u.1.val = v.1.val := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
        have hr : u.2.val = v.2.val := by
          rw [hq] at hval
          omega
        exact Prod.ext (ZMod.val_injective p hq) (ZMod.val_injective p hr) }
  let G : SimpleGraph (Fin n) := SimpleGraph.map emb (polarityGraph p)
  have hdec : DecidableRel G.Adj := Classical.decRel G.Adj
  refine ⟨G, hdec, ?_, ?_⟩
  · refine ⟨fun f => ?_⟩
    have h01 : (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩ := by simp
    let a := f .apex
    let b0 := f (.branch ⟨0, by omega⟩)
    let b1 := f (.branch ⟨1, by omega⟩)
    let s := f (.subdiv ⟨0, by omega⟩ ⟨1, by omega⟩ h01)
    have ha_b0 : G.Adj a b0 := f.toHom.map_rel (by simp [HKGraph])
    have ha_b1 : G.Adj a b1 := f.toHom.map_rel (by simp [HKGraph])
    have hs_b0 : G.Adj s b0 := f.toHom.map_rel (by simp [HKGraph])
    have hs_b1 : G.Adj s b1 := f.toHom.map_rel (by simp [HKGraph])
    obtain ⟨_, ua, ub0, h_ab0, hfa, hfb0⟩ := ha_b0
    obtain ⟨_, ua', ub1, h_ab1, hfa', hfb1⟩ := ha_b1
    obtain ⟨_, us, ub0', h_sb0, hfs, hfb0'⟩ := hs_b0
    obtain ⟨_, us', ub1', h_sb1, hfs', hfb1'⟩ := hs_b1
    have hua : ua' = ua := emb.injective (hfa'.trans hfa.symm)
    have hus : us' = us := emb.injective (hfs'.trans hfs.symm)
    have hub0 : ub0' = ub0 := emb.injective (hfb0'.trans hfb0.symm)
    have hub1 : ub1' = ub1 := emb.injective (hfb1'.trans hfb1.symm)
    rw [hua] at h_ab1
    rw [hus] at h_sb1
    rw [hub0] at h_sb0
    rw [hub1] at h_sb1
    have hne_u : ua ≠ us := fun h => by
      have : a = s := hfa.symm.trans (by rw [h]; exact hfs)
      exact absurd (f.injective this) (by simp)
    have hne_v : ub0 ≠ ub1 := fun h => by
      have : b0 = b1 := hfb0.symm.trans (by rw [h]; exact hfb1)
      have hfin := f.injective this
      simp at hfin
    exact polarityGraph_no_c4 p hne_u hne_v h_ab0 h_ab1 h_sb0 h_sb1
  · have hedge_eq : (polarityGraph p).edgeFinset.card ≤ G.edgeFinset.card := by
      refine Finset.card_le_card_of_injOn (Sym2.map emb) ?_ ?_
      · intro e he
        rw [Finset.mem_coe, mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with
        | _ u v =>
          exact ⟨fun h => he.1 (emb.injective h), u, v, he, rfl, rfl⟩
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective emb.injective heq
    have hsum_deg : p ^ 2 * (p - 1) ≤ 2 * (polarityGraph p).edgeFinset.card := by
      rw [← (polarityGraph p).sum_degrees_eq_twice_card_edges]
      calc p ^ 2 * (p - 1)
          = ∑ _u : ZMod p × ZMod p, (p - 1) := by
            simp [ZMod.card, sq]
        _ ≤ ∑ u : ZMod p × ZMod p, (polarityGraph p).degree u :=
            Finset.sum_le_sum (fun u _ => polarityGraph_degree_ge p u)
    have h2p : m + 1 ≤ 2 * p := by omega
    have h4p2 : (n : ℝ) ≤ 4 * (p : ℝ) ^ 2 := by
      have h1 : n ≤ (m + 1) * (m + 1) := le_of_lt hlt_succ
      have h2 : (m + 1) * (m + 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul h2p h2p
      have h3 : n ≤ 4 * p ^ 2 := by
        calc n ≤ (m + 1) * (m + 1) := h1
          _ ≤ (2 * p) * (2 * p) := h2
          _ = 4 * p ^ 2 := by ring
      exact_mod_cast h3
    have h_n32 : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 8 * (p : ℝ) ^ 3 := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hsq : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 ≤ (8 * (p : ℝ) ^ 3) ^ 2 := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0]
        norm_num
        have : (n : ℝ) ^ 3 ≤ (4 * (p : ℝ) ^ 2) ^ 3 :=
          pow_le_pow_left₀ hn0 h4p2 3
        linarith
      nlinarith [Real.rpow_nonneg hn0 ((3 : ℝ) / 2), pow_nonneg hp0 3]
    have hp_sub : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by
      have : p ≤ 2 * (p - 1) := by omega
      exact_mod_cast this
    have hedge_real : (p : ℝ) ^ 2 * ((p - 1 : ℕ) : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
      have : p ^ 2 * (p - 1) ≤ 2 * G.edgeFinset.card :=
        hsum_deg.trans (Nat.mul_le_mul_left 2 hedge_eq)
      exact_mod_cast this
    nlinarith [sq_nonneg (p : ℝ)]

end LowerBound

end JSP000769
