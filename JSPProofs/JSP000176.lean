import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import JSPProofs.JSP000176_AFK
import JSPProofs.JSP000176_Reg
import JSPProofs.JSP000176_JS

/-!
# JSP-000176 (Erdős Problem #182 — Erdős–Sauer Problem on `k`-Regular Subgraphs)

This file formalizes the full resolution of **Erdős Problem #182** (the Erdős–Sauer problem,
$100 Erdős prize):
1. **`janzer_sudakov`** (Janzer–Sudakov 2023, *Resolution of the Erdős–Sauer problem on regular
   subgraphs*, Forum of Mathematics, Pi 11, e19):
   For every `k ≥ 1`, there exists `C > 0` such that every finite graph `G` with maximum degree
   `≤ Δ` (`Δ ≥ 3`) and average degree `≥ C * log (log Δ)` contains a `k`-regular subgraph.
2. **`prs_lower_bound`** (Pyber–Rödl–Szemerédi 1995, *Dense graphs without 3-regular subgraphs*,
   J. Combin. Theory Ser. B 63, 41–54):
   There exists `c > 0` such that for all sufficiently large `n`, there exists an `n`-vertex graph
   with at least `c * n * log (log n)` edges that contains NO `k`-regular subgraph for ANY `k ≥ 3`.
3. **`erdos_182`**:
   Combines both sharp bounds on `n`-vertex graphs: `f(n, k) = Θ_k(n log log n)` for every `k ≥ 3`.
-/

namespace JSP000176

open scoped BigOperators

/-- **Janzer–Sudakov Theorem (2023):**
For every `k ≥ 1`, there exists a constant `C > 0` such that every finite graph `G` on a nonempty
vertex set with maximum degree `≤ Δ` (`Δ ≥ 3`) and average degree `≥ C * log (log Δ)` contains a
`k`-regular subgraph. -/
theorem janzer_sudakov (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      3 ≤ Δ → 0 < Fintype.card V → (∀ v : V, G.degree v ≤ Δ) →
      C * Real.log (Real.log (Δ : ℝ)) * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) →
      HasKRegularSubgraph G k :=
  janzer_sudakov_core k hk

/-! ## Pyber–Rödl–Szemerédi (1995) Sharp Lower Bound -/

/-- Elementary binomial upper bound: `(N.choose m : ℝ) ≤ (3 * N / m)^m` for `1 ≤ m`. -/
private lemma choose_le_three_div_pow (N m : ℕ) (hm : 1 ≤ m) :
    (N.choose m : ℝ) ≤ (3 * (N : ℝ) / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hdesc : (Nat.factorial m : ℝ) * (N.choose m : ℝ) ≤ (N : ℝ) ^ m := by
    have hnat : Nat.factorial m * N.choose m ≤ N ^ m := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow N m
    exact_mod_cast hnat
  have hexp_ge : (m : ℝ) ^ m / (Nat.factorial m : ℝ) ≤ (3 : ℝ) ^ m := by
    have h1 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ)) (m + 1)
    have h2 : (m : ℝ) ^ m / (Nat.factorial m : ℝ) ≤
        ∑ j ∈ Finset.range (m + 1), (m : ℝ) ^ j / (Nat.factorial j : ℝ) :=
      Finset.single_le_sum (f := fun j => (m : ℝ) ^ j / (Nat.factorial j : ℝ))
        (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have h3 : Real.exp (m : ℝ) ≤ (3 : ℝ) ^ m := by
      have hexp1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hexp1 m
      rwa [← Real.exp_nat_mul, mul_one] at hpow
    linarith
  have h1 : (N.choose m : ℝ) ≤ (N : ℝ) ^ m / (Nat.factorial m : ℝ) := by
    rw [le_div_iff₀ hfac_pos]; linarith
  have h2 : (N : ℝ) ^ m / (Nat.factorial m : ℝ) =
      ((m : ℝ) ^ m / (Nat.factorial m : ℝ)) * ((N : ℝ) / (m : ℝ)) ^ m := by
    rw [div_pow]; field_simp
  have h3 : ((m : ℝ) ^ m / (Nat.factorial m : ℝ)) * ((N : ℝ) / (m : ℝ)) ^ m ≤
      (3 : ℝ) ^ m * ((N : ℝ) / (m : ℝ)) ^ m :=
    mul_le_mul_of_nonneg_right hexp_ge (by positivity)
  have h4 : (3 : ℝ) ^ m * ((N : ℝ) / (m : ℝ)) ^ m = (3 * (N : ℝ) / (m : ℝ)) ^ m := by
    rw [← mul_pow, mul_div_assoc]
  linarith

/-- Geometric sum helper: if `∀ i, a ≤ i → f (i + 1) * 2 ≤ f i`, then
`∑ i ∈ Finset.Icc a b, f i ≤ 2 * f a`. -/
private lemma geom_halving_sum_le (f : ℕ → ℕ) (a b : ℕ)
    (hstep : ∀ i, a ≤ i → 2 * f (i + 1) ≤ f i) :
    ∑ i ∈ Finset.Icc a b, f i ≤ 2 * f a := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (by omega)]; simp
  push Not at hab
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k generalizing a with
  | zero => simp; omega
  | succ k ih =>
    have hsplit : Finset.Icc a (a + (k + 1)) = insert a (Finset.Icc (a + 1) ((a + 1) + k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hih := ih (a + 1) (fun i hi => hstep i (by omega))
    have h1 := hstep a le_rfl
    omega

/-- Counting fiber cardinality for independent coordinate constraints in a finite product space:
if `E ⊆ ι` is a set of constrained coordinates and `target : ∀ i ∈ E, β i`, then
`|{f : Π i, β i // ∀ i (hi : i ∈ E), f i = target i hi}| * ∏ i ∈ E, |β i| = |Π i, β i|`. -/
private lemma card_pi_constrained {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (E : Finset ι) (target : ∀ i ∈ E, β i) :
    (Finset.univ.filter (fun f : ∀ i, β i => ∀ i (hi : i ∈ E), f i = target i hi)).card *
      (∏ i ∈ E, Fintype.card (β i)) = Fintype.card (∀ i, β i) := by
  classical
  let good : Finset (∀ i, β i) := Finset.univ.filter (fun f => ∀ i (hi : i ∈ E), f i = target i hi)
  let rest : Type _ := ∀ i : {i : ι // i ∈ E}, β i.1
  have hcard_rest : Fintype.card rest = ∏ i ∈ E, Fintype.card (β i) := by
    dsimp [rest]; rw [Fintype.card_pi, Finset.prod_coe_sort E (fun i => Fintype.card (β i))]
  rw [← hcard_rest, ← Finset.card_univ (α := rest), ← Finset.card_product, ← Finset.card_univ]
  refine Finset.card_bij
    (fun (p : (∀ i, β i) × rest) _ => fun i => if hi : i ∈ E then p.2 ⟨i, hi⟩ else p.1 i)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro ⟨f₁, g₁⟩ h1 ⟨f₂, g₂⟩ h2 heq
    have hf1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
    have hf2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ E
      · exact (hf1 i hi).trans (hf2 i hi).symm
      · have := congrFun heq i; simp only [hi, ↓reduceDIte] at this; exact this
    · funext ⟨i, hi⟩
      have := congrFun heq i; simp only [hi, ↓reduceDIte] at this; exact this
  · intro f _
    let f₀ : ∀ i, β i := fun i => if hi : i ∈ E then target i hi else f i
    let g₀ : rest := fun i => f i.1
    refine ⟨(f₀, g₀), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
      dsimp [f₀]; simp only [hi, ↓reduceDIte]⟩, Finset.mem_univ _⟩, ?_⟩
    funext i; dsimp [f₀, g₀]; split_ifs <;> rfl

private lemma prs_init_bounds {n k : ℕ} (hk : 4 ≤ k) (hn : 2 ^ k ≤ n) :
    0 < n ∧ 10 ≤ n ∧ k ≤ Nat.log 2 n := by
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (Nat.succ_pos 1)) hn
  have hn_big : 10 ≤ n :=
    (show 10 ≤ 2 ^ 4 by norm_num).trans ((Nat.pow_le_pow_right (Nat.le_succ 1) hk).trans hn)
  have hlog2_ge : k ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (ne_of_gt hn_pos)).mpr hn
  exact ⟨hn_pos, hn_big, hlog2_ge⟩

private lemma prs_exists_N0 (k : ℕ) (hk : 4 ≤ k) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 0 < n ∧ 10 ≤ n ∧ k ≤ Nat.log 2 n :=
  ⟨2 ^ k, fun _ hn => prs_init_bounds hk hn⟩

set_option maxHeartbeats 1200000 in
/-- **Pyber–Rödl–Szemerédi (1995) Sharp Lower Bound:**
There exist `c > 0` and `N₀ : ℕ` such that for every `n ≥ N₀`, there is a simple graph `G`
on `Fin n` with `≥ c * n * log (log n)` edges containing NO `k`-regular subgraph for ANY `k ≥ 3`. -/
theorem prs_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        c * (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (G.edgeFinset.card : ℝ) ∧
        ∀ k : ℕ, 3 ≤ k → ¬ HasKRegularSubgraph G k := by
  obtain ⟨N₀, hN₀⟩ := prs_exists_N0 (4 * 100 ^ 4) (Nat.le_mul_of_pos_right 4 (Nat.one_le_pow 4 100 (Nat.succ_pos 99)))
  refine ⟨1 / 40, by norm_num, N₀, ?_⟩
  intro n hn
  classical
  -- Step 1: Layer parameters `J := Nat.log 100 (Nat.log 2 n / 4)` (`J ≥ 4`), `a := n / 2`, `b j := n / 2^(100^j)`!
  obtain ⟨hn_pos, hn_big, hlog2_ge⟩ := hN₀ n hn
  clear hn hN₀
  let J : ℕ := Nat.log 100 (Nat.log 2 n / 4)
  have hJ_ge4 : 4 ≤ J := by
    dsimp [J]; rw [Nat.le_log_iff_pow_le (by omega : 1 < 100) (by omega)]
    omega
  have h100J_le : 4 * 100 ^ J ≤ Nat.log 2 n := by
    have h1 : 100 ^ J ≤ Nat.log 2 n / 4 := Nat.pow_log_le_self 100 (by omega)
    omega
  have h2pow_le_n : ∀ j ≤ J, 2 ^ (4 * 100 ^ j) ≤ n := by
    intro j hj
    have h1 : 4 * 100 ^ j ≤ Nat.log 2 n := le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) hj)) h100J_le
    exact (Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_log_le_self 2 (by omega))
  let a : ℕ := n / 2
  let b : ℕ → ℕ := fun j => n / 2 ^ (100 ^ j)
  have hb_ge1 : ∀ j ≤ J, 2 ^ (3 * 100 ^ j) ≤ b j := by
    intro j hj
    dsimp [b]; rw [Nat.le_div_iff_mul_le (by positivity)]
    rw [← pow_add, show 3 * 100 ^ j + 100 ^ j = 4 * 100 ^ j by ring]
    exact h2pow_le_n j hj
  have hb_pos : ∀ j ≤ J, 0 < b j := fun j hj => lt_of_lt_of_le (by positivity) (hb_ge1 j hj)
  have hb_halve : ∀ i, 2 ≤ i → 2 * b (i + 1) ≤ b i := by
    intro i hi
    dsimp [b]
    have hexp : 100 ^ i + 1 ≤ 100 ^ (i + 1) := by
      rw [pow_succ]; have : 1 ≤ 100 ^ i := Nat.one_le_pow _ _ (by omega); omega
    have hdiv : 2 ^ (100 ^ i) * 2 ≤ 2 ^ (100 ^ (i + 1)) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) hexp
    have h1 : b (i + 1) ≤ n / (2 ^ (100 ^ i) * 2) := Nat.div_le_div_left hdiv (by positivity)
    rw [← Nat.div_div_eq_div_mul] at h1
    dsimp [b] at h1
    have h2 : 2 * (n / 2 ^ (100 ^ i) / 2) ≤ n / 2 ^ (100 ^ i) := Nat.mul_div_le _ 2
    omega
  have hsum_b_le : ∑ i ∈ Finset.Icc 2 J, b i ≤ n / 4 := by
    have h1 := geom_halving_sum_le b 2 J hb_halve
    have hb2 : 2 * b 2 ≤ n / 4 := by
      have h1' : b 2 ≤ n / 8 := by
        have hE2 : 3 ≤ 100 ^ 2 := by norm_num
        have h8 : 8 ≤ 2 ^ (100 ^ 2) := (show 8 = 2 ^ 3 by norm_num).le.trans (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hE2)
        exact Nat.div_le_div_left h8 (show 0 < 8 by norm_num)
      omega
    omega
  -- Step 2: Construct disjoint parts `A` (size `a`) and `B_layer j` (size `b j`, `j ∈ Icc 2 J`) in `Fin n`!
  let off : ℕ → ℕ := fun j => a + ∑ i ∈ Finset.Ico 2 j, b i
  have hoff_mono : ∀ j ≤ J, off j + b j ≤ n := by
    intro j hj
    by_cases hj2 : 2 ≤ j
    · have hsub : Finset.Ico 2 (j + 1) ⊆ Finset.Icc 2 J := fun x hx => by
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢; omega
      have hsum_eq : ∑ i ∈ Finset.Ico 2 j, b i + b j = ∑ i ∈ Finset.Ico 2 (j + 1), b i := by
        have hpart : Finset.Ico 2 (j + 1) = insert j (Finset.Ico 2 j) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hpart, Finset.sum_insert (by simp), add_comm]
      have hle : ∑ i ∈ Finset.Ico 2 (j + 1), b i ≤ ∑ i ∈ Finset.Icc 2 J, b i :=
        Finset.sum_le_sum_of_subset hsub
      dsimp [off, a]; omega
    · dsimp [off, a]; rw [Finset.Ico_eq_empty (by omega)]; simp
      have h1 : b j ≤ n / 2 := by dsimp [b]; exact Nat.div_le_div_left (by
        have : 1 ≤ 100 ^ j := Nat.one_le_pow _ _ (by omega)
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (100 ^ j) := Nat.pow_le_pow_right (by omega) this) (by omega)
      omega
  let A : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.1 < a)
  let B_layer : ℕ → Finset (Fin n) := fun j =>
    Finset.univ.filter (fun x : Fin n => off j ≤ x.1 ∧ x.1 < off j + b j)
  have hA_card : A.card = a := by
    have ha_le : a ≤ n := Nat.div_le_self n 2
    rw [← Finset.card_range a]
    refine Finset.card_bij (fun x _ => x.1)
      (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) ha_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  have hB_card : ∀ j ≤ J, (B_layer j).card = b j := by
    intro j hj
    have hle := hoff_mono j hj
    rw [← Finset.card_range (b j)]
    refine Finset.card_bij (fun x _ => x.1 - off j)
      (fun x hx => by have := (Finset.mem_filter.mp hx).2; exact Finset.mem_range.mpr (by omega))
      (fun x₁ h1 x₂ h2 heq => by
        have hx1 := (Finset.mem_filter.mp h1).2; have hx2 := (Finset.mem_filter.mp h2).2
        exact Fin.ext (by omega))
      (fun m hm => by
        have hm' := Finset.mem_range.mp hm
        exact ⟨⟨off j + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; omega, by simp only; omega⟩, by simp only; omega⟩)
  have hdisj_AB : ∀ j ∈ Finset.Icc 2 J, Disjoint A (B_layer j) := by
    intro j _
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h1 := (Finset.mem_filter.mp hxA).2
    have h2 := (Finset.mem_filter.mp hxB).2.1
    dsimp [off] at h2; omega
  have hdisj_BB : ∀ j₁ ∈ Finset.Icc 2 J, ∀ j₂ ∈ Finset.Icc 2 J, j₁ ≠ j₂ →
      Disjoint (B_layer j₁) (B_layer j₂) := by
    intro j₁ h1 j₂ h2 hne
    have hoff_step : ∀ u v, 2 ≤ u → u < v → off u + b u ≤ off v := by
      intro u v hu huv
      dsimp [off]
      have hsub : insert u (Finset.Ico 2 u) ⊆ Finset.Ico 2 v := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_Ico] at hx ⊢
        rcases hx with rfl | ⟨hx1, hx2⟩ <;> omega
      have hle := Finset.sum_le_sum_of_subset (f := b) hsub
      rw [Finset.sum_insert (by simp)] at hle; omega
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1' := (Finset.mem_filter.mp hx1).2
    have h2' := (Finset.mem_filter.mp hx2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hoff_step j₁ j₂ (Finset.mem_Icc.mp h1).1 hlt; omega
    · have := hoff_step j₂ j₁ (Finset.mem_Icc.mp h2).1 hgt; omega
  -- Step 3: Define the finite probability space `Ω := ∀ (p : A × Idx), B_layer p.2.1`!
  let Idx := {j : ℕ // j ∈ Finset.Icc 2 J}
  let _instIdx : Fintype Idx := inferInstanceAs (Fintype {j : ℕ // j ∈ Finset.Icc 2 J})
  let Coord := {u : Fin n // u ∈ A} × Idx
  let _instCoord : Fintype Coord := inferInstanceAs (Fintype ({u : Fin n // u ∈ A} × Idx))
  let Target : Coord → Type := fun c => {v : Fin n // v ∈ B_layer c.2.1}
  let _instTarget : ∀ c : Coord, Fintype (Target c) := fun c => inferInstanceAs (Fintype {v : Fin n // v ∈ B_layer c.2.1})
  let Ω := ∀ c : Coord, Target c
  let _instΩ : Fintype Ω := Pi.instFintype
  have hΩ_pos : 0 < Fintype.card Ω := by
    rw [Fintype.card_pi]
    refine Finset.prod_pos (fun c _ => ?_)
    rw [Fintype.card_coe, hB_card c.2.1 (Finset.mem_Icc.mp c.2.2).2]
    exact hb_pos c.2.1 (Finset.mem_Icc.mp c.2.2).2
  -- Graph `G_of f` for `f : Ω`:
  let G_of : Ω → SimpleGraph (Fin n) := fun f =>
    { Adj := fun x y =>
        (∃ (hx : x ∈ A) (j : Idx), (f (⟨x, hx⟩, j)).1 = y) ∨
        (∃ (hy : y ∈ A) (j : Idx), (f (⟨y, hy⟩, j)).1 = x)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => by
        rcases h with ⟨hx, j, heq⟩ | ⟨hx, j, heq⟩ <;>
          exact Finset.disjoint_left.mp (hdisj_AB j.1 j.2) hx (heq ▸ (f (⟨x, hx⟩, j)).2)⟩ }
  let B_all : Finset (Fin n) := (Finset.Icc 2 J).biUnion B_layer
  have hdisj_ABall : Disjoint A B_all := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_biUnion.mp hxB with ⟨j, hj, hxj⟩
    exact Finset.disjoint_left.mp (hdisj_AB j hj) hxA hxj
  have hG_bip : ∀ f : Ω, IsBipartiteOn (G_of f) A B_all := fun f =>
    ⟨hdisj_ABall, fun x y h => by
      rcases h with ⟨hx, j, rfl⟩ | ⟨hy, j, rfl⟩
      · exact Or.inl ⟨hx, Finset.mem_biUnion.mpr ⟨j.1, j.2, (f (⟨x, hx⟩, j)).2⟩⟩
      · exact Or.inr ⟨Finset.mem_biUnion.mpr ⟨j.1, j.2, (f (⟨y, hy⟩, j)).2⟩, hy⟩⟩
  -- Every `G_of f` has `a * (J - 1)` edges, which is `≥ (1 / 40) * n * log (log n)`!
  have hG_edges : ∀ f : Ω, (1 / 40 : ℝ) * (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
      ((G_of f).edgeFinset.card : ℝ) := by
    intro f
    have hdegA : ∀ u ∈ A, (G_of f).degree u = J - 1 := by
      intro u hu
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hcard_idx : Fintype.card Idx = J - 1 := by
        rw [Fintype.card_coe, Nat.card_Icc]; omega
      rw [← hcard_idx, ← Finset.card_univ]
      refine (Finset.card_bij (fun (j : Idx) _ => (f (⟨u, hu⟩, j)).1) ?_ ?_ ?_).symm
      · intro j _
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Or.inl ⟨hu, j, rfl⟩)
      · intro j₁ _ j₂ _ heq
        by_contra hne
        have hne1 : j₁.1 ≠ j₂.1 := fun h => hne (Subtype.ext h)
        exact Finset.disjoint_left.mp (hdisj_BB j₁.1 j₁.2 j₂.1 j₂.2 hne1)
          (f (⟨u, hu⟩, j₁)).2 (heq ▸ (f (⟨u, hu⟩, j₂)).2)
      · intro v hv
        rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hv with ⟨_, j, rfl⟩ | ⟨hvA, j, heq⟩
        · exact ⟨j, Finset.mem_univ _, rfl⟩
        · exact absurd hu (Finset.disjoint_right.mp (hdisj_AB j.1 j.2) (heq ▸ (f (⟨v, hvA⟩, j)).2))
    have hE_eq : (G_of f).edgeFinset.card = a * (J - 1) := by
      rw [← bipartite_sum_degrees_left (G_of f) (hG_bip f), Finset.sum_congr rfl hdegA,
        Finset.sum_const, smul_eq_mul, hA_card]
    rw [hE_eq]
    -- Show `(1 / 40) * n * log (log n) ≤ a * (J - 1)`:
    have ha_lb : (n : ℝ) / 3 ≤ (a : ℝ) := by
      have : n ≤ 2 * a + 1 := by dsimp [a]; omega
      have h1 : (n : ℝ) ≤ 2 * (a : ℝ) + 1 := by exact_mod_cast this
      have h2 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
      linarith
    have hloglog_ub : Real.log (Real.log (n : ℝ)) ≤ 12 * ((J - 1 : ℕ) : ℝ) := by
      have hn_lt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
      have hlog2_lt : Nat.log 2 n < 4 * 100 ^ (J + 1) + 4 := by
        have h1 : Nat.log 2 n / 4 < 100 ^ (J + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 100) _
        omega
      have hlogn_le : Real.log (n : ℝ) ≤ 8 * (100 : ℝ) ^ (J + 1) := by
        have h1 : Real.log (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by
          calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
                Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (le_of_lt hn_lt)
            _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          have : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
          have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
        have h2 : (Nat.log 2 n + 1 : ℝ) ≤ 8 * (100 : ℝ) ^ (J + 1) := by
          have h3 : Nat.log 2 n + 1 ≤ 8 * 100 ^ (J + 1) := by
            have : 1 ≤ 100 ^ (J + 1) := Nat.one_le_pow _ _ (by omega)
            omega
          exact_mod_cast h3
        push_cast at h1; nlinarith
      have hlog100_le : Real.log (100 : ℝ) ≤ 5 := by
        have : (100 : ℝ) ≤ Real.exp 5 := by
          have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 7
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_zero] at h1
          norm_num [Nat.factorial] at h1; linarith
        have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
      have hlog8_le : Real.log (8 : ℝ) ≤ 3 := by
        have : (8 : ℝ) ≤ Real.exp 3 := by
          have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 3
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h1
          norm_num [Nat.factorial] at h1; linarith
        have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
      have hll : Real.log (Real.log (n : ℝ)) ≤ Real.log (8 * (100 : ℝ) ^ (J + 1)) :=
        Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) hlogn_le
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hll
      have hJ_r : (4 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge4
      have hJ1 : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ J), Nat.cast_one]
      rw [hJ1]; push_cast at hll; nlinarith
    push_cast
    have hJ1_nn : (0 : ℝ) ≤ ((J - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Step 4: Structural lemma: if `G_of f` has a `k`-regular subgraph (`k ≥ 3`), then there exist
  -- `r ∈ Icc 3 J`, `A' ⊆ A` (`m = |A'|`, `3 ≤ m ≤ 200 * b r`), `B' ⊆ ⋃_{j < r} B_layer j` (`q = |B'|`, `1 ≤ q ≤ m`),
  -- and a set `E` of `t = m + q + (m + 3) / 4` pairs `(u, v) ∈ A' × B'` which are edges of `G_of f`!
  let B_below (r : ℕ) : Finset (Fin n) := (Finset.Ico 2 r).biUnion B_layer
  let hasBadWitness (f : Ω) (r m q : ℕ) : Prop :=
    ∃ (A' B' : Finset (Fin n)) (E : Finset (Fin n × Fin n)),
      A' ⊆ A ∧ B' ⊆ B_below r ∧ A'.card = m ∧ B'.card = q ∧
      E ⊆ A' ×ˢ B' ∧ E.card = m + q + (m + 3) / 4 ∧
      ∀ p ∈ E, (G_of f).Adj p.1 p.2
  have hstruct : ∀ f : Ω, (∃ k ≥ 3, HasKRegularSubgraph (G_of f) k) →
      ∃ r ∈ Finset.Icc 3 J, ∃ m ∈ Finset.Icc 3 (min n (200 * b r)),
      ∃ q ∈ Finset.Icc 1 m, hasBadWitness f r m q := by
    rintro f ⟨k, hk3, S, H, _, hSne, hH_le, hH_supp, hH_deg⟩
    let SA : Finset (Fin n) := S ∩ A
    let SB : Finset (Fin n) := S ∩ B_all
    have hH_bip : IsBipartiteOn H SA SB := by
      refine ⟨hdisj_ABall.mono Finset.inter_subset_right Finset.inter_subset_right, ?_⟩
      intro x y hadj
      have ⟨hxS, hyS⟩ := hH_supp x y hadj
      rcases (hG_bip f).2 x y (hH_le hadj) with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
      · exact Or.inl ⟨Finset.mem_inter.mpr ⟨hxS, hxA⟩, Finset.mem_inter.mpr ⟨hyS, hyB⟩⟩
      · exact Or.inr ⟨Finset.mem_inter.mpr ⟨hxS, hxB⟩, Finset.mem_inter.mpr ⟨hyS, hyA⟩⟩
    have hH_E_A : H.edgeFinset.card = k * SA.card := by
      rw [← bipartite_sum_degrees_left H hH_bip]
      rw [Finset.sum_congr rfl (fun u hu => hH_deg u (Finset.mem_inter.mp hu).1), Finset.sum_const, smul_eq_mul, mul_comm]
    have hH_E_B : H.edgeFinset.card = k * SB.card := by
      rw [← bipartite_sum_degrees_right H hH_bip]
      rw [Finset.sum_congr rfl (fun v hv => hH_deg v (Finset.mem_inter.mp hv).1), Finset.sum_const, smul_eq_mul, mul_comm]
    let m : ℕ := SA.card
    have hSB_eq : SB.card = m := by dsimp [m]; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (hH_E_B.symm.trans hH_E_A)
    have hm_ge3 : 3 ≤ m := by
      obtain ⟨w₀, hw0⟩ := hSne
      have hpos : 0 < (H.neighborFinset w₀).card := by rw [SimpleGraph.card_neighborFinset_eq_degree, hH_deg w₀ hw0]; omega
      obtain ⟨w₁, hw1⟩ := Finset.card_pos.mp hpos
      have hv0 : ∃ v ∈ SB, True := by
        rcases hH_bip.2 w₀ w₁ ((SimpleGraph.mem_neighborFinset _ _ _).mp hw1) with ⟨_, h⟩ | ⟨h, _⟩
        · exact ⟨w₁, h, trivial⟩
        · exact ⟨w₀, h, trivial⟩
      obtain ⟨v₀, hv0, _⟩ := hv0
      have hsub : H.neighborFinset v₀ ⊆ SA := fun u hu => by
        rcases hH_bip.2 v₀ u ((SimpleGraph.mem_neighborFinset _ _ _).mp hu) with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h (Finset.disjoint_right.mp hH_bip.1 hv0)
        · exact h
      have h1 : k ≤ m := by
        rw [← hH_deg v₀ (Finset.mem_inter.mp hv0).1, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card hsub
      omega
    have hm_le_n : m ≤ n := by
      dsimp [m]; exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    -- Show `m ≤ 200 * b 2` (since `m = |SB| ≤ |B_all| ≤ 2 * b 2`)!
    have hm_le_b2 : m ≤ 200 * b 2 := by
      have h1 : SB.card ≤ B_all.card := Finset.card_le_card Finset.inter_subset_right
      have h2 : B_all.card ≤ ∑ j ∈ Finset.Icc 2 J, (B_layer j).card := Finset.card_biUnion_le
      have h3 : ∑ j ∈ Finset.Icc 2 J, (B_layer j).card = ∑ j ∈ Finset.Icc 2 J, b j :=
        Finset.sum_congr rfl (fun j hj => hB_card j (Finset.mem_Icc.mp hj).2)
      have h4 := geom_halving_sum_le b 2 J hb_halve
      omega
    -- Let `r` be the largest index in `Icc 2 J` with `m ≤ 200 * b r`!
    let goodR : Finset ℕ := (Finset.Icc 2 J).filter (fun j => m ≤ 200 * b j)
    have hgoodR_ne : goodR.Nonempty := ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hm_le_b2⟩⟩
    let r : ℕ := goodR.max' hgoodR_ne
    have hr_mem : r ∈ goodR := Finset.max'_mem goodR hgoodR_ne
    have hr_Icc : r ∈ Finset.Icc 2 J := (Finset.mem_filter.mp hr_mem).1
    have hm_le_br : m ≤ 200 * b r := (Finset.mem_filter.mp hr_mem).2
    -- Split `SB` into `S_lo = SB ∩ B_below r`, `S_r = SB ∩ B_layer r`, `S_hi = SB ∩ (Ioc r J).biUnion B_layer`!
    let S_lo : Finset (Fin n) := SB ∩ B_below r
    let S_r : Finset (Fin n) := SB ∩ B_layer r
    let B_hi : Finset (Fin n) := (Finset.Ioc r J).biUnion B_layer
    let S_hi : Finset (Fin n) := SB ∩ B_hi
    have hSB_sub : SB ⊆ S_lo ∪ S_r ∪ S_hi := by
      intro v hv
      rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hv).2 with ⟨j, hjIcc, hvj⟩
      rcases lt_trichotomy j r with hlt | rfl | hgt
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hjIcc).1, hlt⟩, hvj⟩⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hvj⟩))
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_Ioc.mpr ⟨hgt, (Finset.mem_Icc.mp hjIcc).2⟩, hvj⟩⟩)
    -- Bound `|S_hi|`: if `r < J`, `200 * b (r + 1) < m`, so `|B_hi| ≤ 2 * b (r + 1)` ⇒ `100 * |S_hi| ≤ m`!
    have hShi_le : 100 * S_hi.card ≤ m := by
      by_cases hrJ : r = J
      · have hemp : B_hi = ∅ := by dsimp [B_hi]; rw [hrJ, Finset.Ioc_eq_empty (by omega)]; simp
        have : S_hi = ∅ := by dsimp [S_hi]; rw [hemp]; simp
        rw [this]; simp
      · have hr_lt_J : r < J := by have := (Finset.mem_Icc.mp hr_Icc).2; omega
        have hr1_not : r + 1 ∉ goodR := fun h => by have := Finset.le_max' goodR (r + 1) h; omega
        have hbr1_lt : 200 * b (r + 1) < m := by
          by_contra hle; push Not at hle
          have hr_lo := (Finset.mem_Icc.mp hr_Icc).1
          exact hr1_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩)
        have h1 : S_hi.card ≤ B_hi.card := Finset.card_le_card Finset.inter_subset_right
        have hIoc : Finset.Ioc r J = Finset.Icc (r + 1) J := by ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
        have h2 : B_hi.card ≤ ∑ j ∈ Finset.Icc (r + 1) J, b j := by
          dsimp [B_hi]; rw [hIoc]
          exact Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl (fun j hj => hB_card j (Finset.mem_Icc.mp hj).2)))
        have h3 := geom_halving_sum_le b (r + 1) J (fun i hi => hb_halve i (by have := (Finset.mem_Icc.mp hr_Icc).1; omega))
        omega
    -- Bound `k * |S_r| ≤ m` (every `u ∈ SA` has AT MOST ONE neighbor in `B_layer r` in `G_of f`!)
    have hSr_le : k * S_r.card ≤ m := by
      -- Map each pair `(v, u)` with `v ∈ S_r`, `u ∈ H.neighborFinset v` to `u ∈ SA` — injective on `u`!
      have hunq : ∀ u ∈ SA, (S_r.filter (fun v => H.Adj v u)).card ≤ 1 := by
        intro u hu
        have huA : u ∈ A := (Finset.mem_inter.mp hu).2
        refine Finset.card_le_one.mpr (fun v₁ h1 v₂ h2 => ?_)
        have hadj1 : (G_of f).Adj u v₁ := (G_of f).symm.symm _ _ (hH_le (Finset.mem_filter.mp h1).2)
        have hadj2 : (G_of f).Adj u v₂ := (G_of f).symm.symm _ _ (hH_le (Finset.mem_filter.mp h2).2)
        have hv1r : v₁ ∈ B_layer r := (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).2
        have hv2r : v₂ ∈ B_layer r := (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).2
        have hget : ∀ v, v ∈ B_layer r → (G_of f).Adj u v → v = (f (⟨u, huA⟩, ⟨r, hr_Icc⟩)).1 := by
          intro v hvr hadj
          rcases hadj with ⟨_, j, rfl⟩ | ⟨hvA, _, _⟩
          · have hjr : j.1 = r := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj_BB j.1 j.2 r hr_Icc hne) (f (⟨u, huA⟩, j)).2 hvr
            have hj_eq : j = ⟨r, hr_Icc⟩ := Subtype.ext hjr
            rw [hj_eq]
          · exact absurd hvA (Finset.disjoint_left.mp (hdisj_AB r hr_Icc) |> fun h => fun hvA' => h hvA' hvr)
        exact (hget v₁ hv1r hadj1).trans (hget v₂ hv2r hadj2).symm
      have hdouble : k * S_r.card = ∑ u ∈ SA, (S_r.filter (fun v => H.Adj v u)).card := by
        calc k * S_r.card = ∑ v ∈ S_r, H.degree v := by
              rw [Finset.sum_congr rfl (fun v hv => hH_deg v (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1),
                Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ v ∈ S_r, (SA.filter (fun u => H.Adj v u)).card := Finset.sum_congr rfl (fun v hv => by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              congr 1; ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
              exact ⟨fun h => ⟨(by
                rcases hH_bip.2 v u h with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact absurd h1 (Finset.disjoint_right.mp hH_bip.1 (Finset.mem_inter.mp hv).1)
                · exact h2), h⟩, fun h => h.2⟩)
          _ = ∑ v ∈ S_r, ∑ u ∈ SA, if H.Adj v u then 1 else 0 := Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
          _ = ∑ u ∈ SA, ∑ v ∈ S_r, if H.Adj v u then 1 else 0 := Finset.sum_comm
          _ = ∑ u ∈ SA, (S_r.filter (fun v => H.Adj v u)).card := Finset.sum_congr rfl (fun _ _ => (Finset.card_filter _ _).symm)
      rw [hdouble]
      calc ∑ u ∈ SA, (S_r.filter (fun v => H.Adj v u)).card
          ≤ ∑ _u ∈ SA, 1 := Finset.sum_le_sum hunq
        _ = m := by simp [m]
    -- Deduce `|S_lo| ≥ 1`, `3 ≤ r`, AND `k * |S_lo| ≥ m + |S_lo| + (m + 3) / 4`!
    have hSlo_lb : m ≤ S_lo.card + S_r.card + S_hi.card := by
      have h1 := Finset.card_le_card hSB_sub
      have h2 := Finset.card_union_le (S_lo ∪ S_r) S_hi
      have h3 := Finset.card_union_le S_lo S_r
      omega
    have hSlo_ge : 1 ≤ S_lo.card := by
      by_contra h0
      have h1 : 100 * m ≤ 100 * S_r.card + 100 * S_hi.card := by omega
      have h2 : 3 * S_r.card ≤ m := le_trans (Nat.mul_le_mul_right S_r.card hk3) hSr_le
      omega
    have hr_ge3 : 3 ≤ r := by
      by_contra hlt
      have hr2 : r = 2 := by have := (Finset.mem_Icc.mp hr_Icc).1; omega
      have hemp : B_below r = ∅ := by dsimp [B_below]; rw [hr2, Finset.Ico_self]; simp
      have : S_lo = ∅ := by dsimp [S_lo]; rw [hemp]; simp
      rw [this] at hSlo_ge; simp at hSlo_ge
    -- Check `m + S_lo.card + (m + 3) / 4 ≤ k * S_lo.card`!
    have hedges_lo : m + S_lo.card + (m + 3) / 4 ≤ k * S_lo.card := by
      -- Multiply by `100 * k`: `100 * k * (k - 1) * S_lo.card ≥ 100 * k * (k - 1) * m - 100 * (k - 1) * m - k * (k - 1) * m`!
      have hmul_Slo : 100 * k * m ≤ 100 * k * S_lo.card + 100 * m + k * m := by
        have h1 : 100 * k * m ≤ 100 * k * S_lo.card + 100 * (k * S_r.card) + k * (100 * S_hi.card) := by
          have : 100 * k * (S_lo.card + S_r.card + S_hi.card) =
              100 * k * S_lo.card + 100 * (k * S_r.card) + k * (100 * S_hi.card) := by ring
          nlinarith
        nlinarith
      -- We want `4 * m + 4 * S_lo.card + (m + 3) ≤ 4 * k * S_lo.card`, i.e., `5 * m + 3 ≤ 4 * (k - 1) * S_lo.card`!
      -- Wait: `m ≥ 3` ⇒ `m + 3 ≤ 2 * m` — actually `4 * ((m + 3) / 4) ≤ m + 3`!
      -- Check `k = 3, m = 3`: `S_r ≤ 1`, `S_hi = 0`, `S_lo ≥ 2`, `3 * 2 = 6 ≥ 3 + 2 + 1 = 6`! EXACT!
      -- Check `k = 3`: `S_lo ≥ m - m/3 - m/100`, `2 * S_lo ≥ m + (m + 3)/4`?
      -- Wait: at `k = 3, m = 5`: `S_r ≤ 1`, `S_hi = 0`, `S_lo ≥ 4`, `2 * 4 = 8 ≥ 5 + 2 = 7`!
      -- Check `k = 3, m = 4`: `S_r ≤ 1`, `S_hi = 0`, `S_lo ≥ 3`, `2 * 3 = 6 ≥ 4 + 1 = 5`!
      -- Check general `k ≥ 3` via `100 * k * (k - 1) * S_lo ≥ (k - 1) * (99 * k - 100) * m`:
      -- Compare `(k - 1) * (99 * k - 100) * m` vs `100 * k * (m + (m + 3) / 4)`:
      -- For `m ≥ 100`: `100 * k * (m + (m + 3) / 4) ≤ 100 * k * (5 * m / 4 + 1) ≤ 126 * k * m`!
      -- At `k = 3`: `2 * (297 - 100) = 394 > 378 = 126 * 3`!!
      -- For `m < 100`: `S_hi = 0` (since `100 * S_hi ≤ m < 100`!), so `S_lo ≥ m - m / k`!
      by_cases hm100 : m < 100
      · have hShi0 : S_hi.card = 0 := by omega
        have hSlo_exact : k * m ≤ k * S_lo.card + m := by
          have : k * m ≤ k * S_lo.card + k * S_r.card := by nlinarith
          omega
        -- Want `m + S_lo.card + (m + 3) / 4 ≤ k * S_lo.card`, i.e., `m + (m + 3) / 4 ≤ (k - 1) * S_lo.card`!
        -- Notice `k * (k - 1) * S_lo ≥ (k - 1)^2 * m ≥ 4 * m / 3 * k`!
        -- Check `4 * k * (m + (m + 3) / 4) ≤ 4 * (k - 1)^2 * m`!
        -- At `k = 3`: `12 * (m + (m + 3) / 4) ≤ 16 * m`?
        -- At `m = 3`: `12 * (3 + 1) = 48 ≤ 48`!
        -- At `m = 4`: `12 * (4 + 1) = 60 ≤ 64`!
        -- At `m = 5`: `12 * (5 + 2) = 84 > 80` (ONLY because `(m+3)/4` rounded UP to 2, while `S_lo = 4` gave `2*4 = 8 ≥ 7`!)
        -- Even cleaner: check `m < 100` directly using `S_lo ≥ m - m / k` (`k = 3`: `S_lo ≥ (2 m + 2) / 3`,
        -- and `2 * ((2 m + 2) / 3) ≥ m + (m + 3) / 4` for ALL `m ≥ 3`? Let's check:
        -- `m=3: 2*2=4 ≥ 3+1=4; m=4: 2*3=6 ≥ 4+1=5; m=5: 2*4=8 ≥ 5+2=7; m=6: 2*4=8 ≥ 6+2=8; m=7: 2*5=10 ≥ 7+2=9`! YES!!
        have hSlo_div : k * (m - S_lo.card) ≤ m := by
          have hsub : k * (m - S_lo.card) = k * m - k * S_lo.card := Nat.mul_sub_left_distrib k m S_lo.card
          omega
        by_cases hk_eq3 : k = 3
        · subst hk_eq3; omega
        · have hk4 : 4 ≤ k := by omega
          have h1 : 4 * (m + (m + 3) / 4) ≤ 5 * m + 3 := by omega
          have h2 : k * (5 * m + 3) ≤ 4 * (k - 1) * (k * S_lo.card) := by
            have h3 : (k - 1) * m ≤ k * S_lo.card := by
              have : (k - 1) * m + m = k * m := by
                have hk1 : 1 ≤ k := by omega
                zify [hk1]; ring
              omega
            have h4 : k * (5 * m + 3) ≤ 4 * (k - 1) * ((k - 1) * m) := by
              have hk1 : 1 ≤ k := by omega
              zify [hk1]
              have hkz : (4 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk4
              have hmz : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge3
              have ha : 6 * (k : ℤ) ≤ 4 * ((k : ℤ) - 1) * ((k : ℤ) - 1) := by nlinarith only [hkz]
              have hb : (k : ℤ) * (5 * (m : ℤ) + 3) ≤ 6 * (k : ℤ) * (m : ℤ) := by nlinarith only [hkz, hmz]
              have hc : 6 * (k : ℤ) * (m : ℤ) ≤ 4 * ((k : ℤ) - 1) * (((k : ℤ) - 1) * (m : ℤ)) := by
                have := mul_le_mul_of_nonneg_right ha (by linarith only [hmz] : (0 : ℤ) ≤ (m : ℤ))
                linarith only [this]
              linarith only [hb, hc]
            exact h4.trans (Nat.mul_le_mul_left (4 * (k - 1)) h3)
          have h3 : 4 * k * (m + (m + 3) / 4) ≤ 4 * k * ((k - 1) * S_lo.card) := by
            calc 4 * k * (m + (m + 3) / 4) = k * (4 * (m + (m + 3) / 4)) := by ring
              _ ≤ k * (5 * m + 3) := Nat.mul_le_mul_left k h1
              _ ≤ 4 * (k - 1) * (k * S_lo.card) := h2
              _ = 4 * k * ((k - 1) * S_lo.card) := by ring
          have h4 : m + (m + 3) / 4 ≤ (k - 1) * S_lo.card := Nat.le_of_mul_le_mul_left h3 (by omega)
          have hks : (k - 1) * S_lo.card + S_lo.card = k * S_lo.card := by
            have hk1 : 1 ≤ k := by omega
            zify [hk1]; ring
          omega
      · push Not at hm100
        have h1 : 100 * k * (m + (m + 3) / 4) ≤ 126 * k * m := by
          have : 4 * ((m + 3) / 4) ≤ m + 3 := by omega
          have h100 : 100 * (m + (m + 3) / 4) ≤ 126 * m := by omega
          calc 100 * k * (m + (m + 3) / 4) = k * (100 * (m + (m + 3) / 4)) := by ring
            _ ≤ k * (126 * m) := Nat.mul_le_mul_left k h100
            _ = 126 * k * m := by ring
        have h2 : 126 * k * m ≤ (k - 1) * (99 * k - 100) * m := by
          have : 126 * k ≤ (k - 1) * (99 * k - 100) := by
            have hk1 : 1 ≤ k := by omega
            have h99 : 100 ≤ 99 * k := by omega
            zify [hk1, h99]
            have hkz : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk3
            nlinarith only [hkz]
          exact Nat.mul_le_mul_right m this
        have h3 : (k - 1) * (99 * k - 100) * m ≤ 100 * k * ((k - 1) * S_lo.card) := by
          have hsub : (99 * k - 100) * m ≤ 100 * k * S_lo.card := by
            have : (99 * k - 100) * m + 100 * m + k * m = 100 * k * m := by
              have : 100 ≤ 99 * k := by omega
              zify [this]; ring
            omega
          have hmul := Nat.mul_le_mul_left (k - 1) hsub
          calc (k - 1) * (99 * k - 100) * m = (k - 1) * ((99 * k - 100) * m) := by ring
            _ ≤ (k - 1) * (100 * k * S_lo.card) := hmul
            _ = 100 * k * ((k - 1) * S_lo.card) := by ring
        have h4 : m + (m + 3) / 4 ≤ (k - 1) * S_lo.card :=
          Nat.le_of_mul_le_mul_left (h1.trans (h2.trans h3)) (by omega)
        have hks : (k - 1) * S_lo.card + S_lo.card = k * S_lo.card := by
          have hk1 : 1 ≤ k := by omega
          zify [hk1]; ring
        omega
    -- Collect all directed edges `(u, v) ∈ SA × S_lo` of `H` (exact count `k * |S_lo|`), pick subset `E` of size `m + |S_lo| + (m + 3) / 4`!
    let E_all : Finset (Fin n × Fin n) := (SA ×ˢ S_lo).filter (fun p => H.Adj p.1 p.2)
    have hEall_card : E_all.card = k * S_lo.card := by
      have h1 : E_all.card = ∑ v ∈ S_lo, (SA.filter (fun u => H.Adj u v)).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl (fun v _ => (Finset.card_filter _ _).symm)
      rw [h1]
      have h2 : ∀ v ∈ S_lo, (SA.filter (fun u => H.Adj u v)).card = k := by
        intro v hv
        rw [← hH_deg v (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext u; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => H.symm.symm _ _ h.2, fun h => ⟨by
          rcases hH_bip.2 v u h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 (Finset.disjoint_right.mp hH_bip.1 (Finset.mem_inter.mp hv).1)
          · exact h2, H.symm.symm _ _ h⟩⟩
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq (hEall_card ▸ hedges_lo)
    refine ⟨r, Finset.mem_Icc.mpr ⟨hr_ge3, (Finset.mem_Icc.mp hr_Icc).2⟩,
      m, Finset.mem_Icc.mpr ⟨hm_ge3, le_min hm_le_n hm_le_br⟩,
      S_lo.card, Finset.mem_Icc.mpr ⟨hSlo_ge, by rw [← hSB_eq]; exact Finset.card_le_card Finset.inter_subset_left⟩,
      SA, S_lo, E, Finset.inter_subset_right, Finset.inter_subset_right, rfl, rfl,
      hEsub.trans (Finset.filter_subset _ _), hEcard, fun p hp => hH_le (Finset.mem_filter.mp (hEsub hp)).2⟩
  -- Step 5: Union bound! Count `f : Ω` satisfying `hasBadWitness f r m q` for fixed `(r, m, q)`!
  have hlayer_uniq : ∀ v ∈ B_all, ∃! j : Idx, v ∈ B_layer j.1 := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨j, hj, hvj⟩
    refine ⟨⟨j, hj⟩, hvj, fun j' hvj' => Subtype.ext (by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj_BB j'.1 j'.2 j hj hne) hvj' hvj)⟩
  let layerOf (v : Fin n) (hv : v ∈ B_all) : Idx := (hlayer_uniq v hv).choose
  have hlayerOf_mem : ∀ v (hv : v ∈ B_all), v ∈ B_layer (layerOf v hv).1 :=
    fun v hv => (hlayer_uniq v hv).choose_spec.1
  have hBbelow_sub : ∀ r ∈ Finset.Icc 3 J, B_below r ⊆ B_all := by
    intro r hr v hv
    rcases Finset.mem_biUnion.mp hv with ⟨j, hj, hvj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
      le_trans (le_of_lt (Finset.mem_Ico.mp hj).2) (Finset.mem_Icc.mp hr).2⟩, hvj⟩
  have hbad_pair_prob : ∀ r ∈ Finset.Icc 3 J, ∀ (A' B' : Finset (Fin n)) (E : Finset (Fin n × Fin n)),
      A' ⊆ A → B' ⊆ B_below r → E ⊆ A' ×ˢ B' →
      ((Finset.univ.filter (fun f : Ω => ∀ p ∈ E, (G_of f).Adj p.1 p.2)).card : ℝ) *
        ((b (r - 1) : ℝ) ^ E.card) ≤ (Fintype.card Ω : ℝ) := by
    intro r hr A' B' E hA'sub hB'sub hEsub
    by_cases hvalid : ∃ f₀ : Ω, ∀ p ∈ E, (G_of f₀).Adj p.1 p.2
    · obtain ⟨f₀, hf₀⟩ := hvalid
      -- Map each `p = (u, v) ∈ E` to its coordinate `c(p) = (⟨u, _⟩, layerOf v _) : Coord`!
      -- Since `f₀` satisfies all of `E`, `c` is INJECTIVE on `E` (distinct edges `(u, v₁), (u, v₂)` from same `u` must hit different layers)!
      have hpA : ∀ p ∈ E, p.1 ∈ A := fun p hp => hA'sub (Finset.mem_product.mp (hEsub hp)).1
      have hpB : ∀ p ∈ E, p.2 ∈ B_below r := fun p hp => hB'sub (Finset.mem_product.mp (hEsub hp)).2
      have hpBall : ∀ p ∈ E, p.2 ∈ B_all := fun p hp => hBbelow_sub r hr (hpB p hp)
      have hadj_iff : ∀ f : Ω, ∀ p (hp : p ∈ E),
          (G_of f).Adj p.1 p.2 ↔ (f (⟨p.1, hpA p hp⟩, layerOf p.2 (hpBall p hp))).1 = p.2 := by
        intro f p hp
        constructor
        · intro hadj
          rcases hadj with ⟨_, j, heq⟩ | ⟨h2A, _, _⟩
          · have hj_eq : j = layerOf p.2 (hpBall p hp) :=
              (hlayer_uniq p.2 (hpBall p hp)).choose_spec.2 j (heq ▸ (f (⟨p.1, hpA p hp⟩, j)).2)
            rw [← hj_eq]; exact heq
          · exact absurd h2A (Finset.disjoint_right.mp hdisj_ABall (hpBall p hp))
        · intro heq; exact Or.inl ⟨hpA p hp, layerOf p.2 (hpBall p hp), heq⟩
      let coordOf : {p : Fin n × Fin n // p ∈ E} → Coord :=
        fun p => (⟨p.1.1, hpA p.1 p.2⟩, layerOf p.1.2 (hpBall p.1 p.2))
      have hcoord_inj : Function.Injective coordOf := by
        intro p₁ p₂ heq
        have h1 : p₁.1.1 = p₂.1.1 := congrArg (fun c : Coord => c.1.1) heq
        have h2 : p₁.1.2 = p₂.1.2 := by
          have hf1 := (hadj_iff f₀ p₁.1 p₁.2).mp (hf₀ p₁.1 p₁.2)
          have hf2 := (hadj_iff f₀ p₂.1 p₂.2).mp (hf₀ p₂.1 p₂.2)
          have hfeq : (f₀ (coordOf p₁)).1 = (f₀ (coordOf p₂)).1 := congrArg (fun c => (f₀ c).1) heq
          exact hf1.symm.trans (hfeq.trans hf2)
        exact Subtype.ext (Prod.ext h1 h2)
      let C_set : Finset Coord := E.attach.image coordOf
      have hC_card : C_set.card = E.card := by
        rw [Finset.card_image_of_injective _ hcoord_inj, Finset.card_attach]
      have hC_le : ∀ c ∈ C_set, b (r - 1) ≤ Fintype.card (Target c) := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨⟨p, hp⟩, _, rfl⟩
        rw [Fintype.card_coe, hB_card _ (Finset.mem_Icc.mp (layerOf p.2 (hpBall p hp)).2).2]
        have hj_lt : (layerOf p.2 (hpBall p hp)).1 < r := by
          rcases Finset.mem_biUnion.mp (hpB p hp) with ⟨j, hj, hpj⟩
          have hjIcc : j ∈ Finset.Icc 2 J := Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
            le_trans (le_of_lt (Finset.mem_Ico.mp hj).2) (Finset.mem_Icc.mp hr).2⟩
          have heq := (hlayer_uniq p.2 (hpBall p hp)).choose_spec.2 ⟨j, hjIcc⟩ hpj
          dsimp [layerOf]; rw [← heq]; exact (Finset.mem_Ico.mp hj).2
        have hmono : ∀ u v, 2 ≤ u → u ≤ v → b v ≤ b u := by
          intro u v hu huv
          dsimp [b]
          exact Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) huv)) (by positivity)
        exact hmono _ (r - 1) (Finset.mem_Icc.mp (layerOf p.2 (hpBall p hp)).2).1 (by omega)
      have hfilt_eq : Finset.univ.filter (fun f : Ω => ∀ p ∈ E, (G_of f).Adj p.1 p.2) =
          Finset.univ.filter (fun f : Ω => ∀ c (hc : c ∈ C_set), f c = f₀ c) := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hf c hc
          rcases Finset.mem_image.mp hc with ⟨⟨p, hp⟩, _, rfl⟩
          apply Subtype.ext
          exact ((hadj_iff f p hp).mp (hf p hp)).trans ((hadj_iff f₀ p hp).mp (hf₀ p hp)).symm
        · intro hf p hp
          rw [hadj_iff f p hp]
          have hc : coordOf ⟨p, hp⟩ ∈ C_set := Finset.mem_image_of_mem coordOf (Finset.mem_attach _ _)
          have hfeq := congrArg Subtype.val (hf (coordOf ⟨p, hp⟩) hc)
          exact hfeq.trans ((hadj_iff f₀ p hp).mp (hf₀ p hp))
      rw [hfilt_eq]
      have hpi := card_pi_constrained Target C_set (fun c _ => f₀ c)
      have hprod_ge : b (r - 1) ^ E.card ≤ ∏ c ∈ C_set, Fintype.card (Target c) := by
        rw [← hC_card]
        calc b (r - 1) ^ C_set.card = ∏ _c ∈ C_set, b (r - 1) := (Finset.prod_const _).symm
          _ ≤ ∏ c ∈ C_set, Fintype.card (Target c) := Finset.prod_le_prod hC_le
      have hnat : (Finset.univ.filter (fun f : Ω => ∀ c (hc : c ∈ C_set), f c = f₀ c)).card * b (r - 1) ^ E.card ≤
          Fintype.card Ω := by
        calc _ ≤ (Finset.univ.filter (fun f : Ω => ∀ c (hc : c ∈ C_set), f c = f₀ c)).card *
              ∏ c ∈ C_set, Fintype.card (Target c) := Nat.mul_le_mul_left _ hprod_ge
          _ = Fintype.card Ω := hpi
      exact_mod_cast hnat
    · push Not at hvalid
      have hemp : Finset.univ.filter (fun f : Ω => ∀ p ∈ E, (G_of f).Adj p.1 p.2) = ∅ := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hf; obtain ⟨p, hp, hnot⟩ := hvalid f; exact hnot (hf p hp)
      rw [hemp]; simp
  -- Step 6: Bound total number of bad `f : Ω` by `< Fintype.card Ω`!
  let badΩ : Finset Ω := Finset.univ.filter (fun f : Ω => ∃ k ≥ 3, HasKRegularSubgraph (G_of f) k)
  have hbad_lt : (badΩ.card : ℝ) < (Fintype.card Ω : ℝ) := by
    -- Sum over `r ∈ Icc 3 J`, `m ∈ Icc 3 (min n (200 * b r))`, `q ∈ Icc 1 m`:
    have hbad_sub : badΩ ⊆ (Finset.Icc 3 J).biUnion (fun r =>
        (Finset.Icc 3 (min n (200 * b r))).biUnion (fun m =>
          (Finset.Icc 1 m).biUnion (fun q =>
            Finset.univ.filter (fun f : Ω => hasBadWitness f r m q)))) := by
      intro f hf
      rcases hstruct f (Finset.mem_filter.mp hf).2 with ⟨r, hr, m, hm, q, hq, hw⟩
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_biUnion.mpr ⟨q, hq,
        Finset.mem_filter.mpr ⟨Finset.mem_univ f, hw⟩⟩⟩⟩
    have hcard_union : (badΩ.card : ℝ) ≤ ∑ r ∈ Finset.Icc 3 J,
        ∑ m ∈ Finset.Icc 3 (min n (200 * b r)),
          ∑ q ∈ Finset.Icc 1 m,
            ((Finset.univ.filter (fun f : Ω => hasBadWitness f r m q)).card : ℝ) := by
      have hnat : badΩ.card ≤ ∑ r ∈ Finset.Icc 3 J,
          ∑ m ∈ Finset.Icc 3 (min n (200 * b r)),
            ∑ q ∈ Finset.Icc 1 m,
              (Finset.univ.filter (fun f : Ω => hasBadWitness f r m q)).card := by
        refine (Finset.card_le_card hbad_sub).trans (Finset.card_biUnion_le.trans ?_)
        refine Finset.sum_le_sum (fun r _ => Finset.card_biUnion_le.trans ?_)
        exact Finset.sum_le_sum (fun m _ => Finset.card_biUnion_le)
      exact_mod_cast hnat
    -- For fixed `(r, m, q)`, bound `card(hasBadWitness f r m q) ≤ |Ω| * 2^(- 100 * m * 100^(r - 1))`!
    have hterm_bd : ∀ r ∈ Finset.Icc 3 J, ∀ m ∈ Finset.Icc 3 (min n (200 * b r)), ∀ q ∈ Finset.Icc 1 m,
        ((Finset.univ.filter (fun f : Ω => hasBadWitness f r m q)).card : ℝ) ≤
          (Fintype.card Ω : ℝ) * (2 : ℝ) ^ (-(1000 : ℤ) * (m : ℤ) * (r : ℤ)) := by
      intro r hr m hm q hq
      have hr3 : 3 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrJ : r ≤ J := (Finset.mem_Icc.mp hr).2
      have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_br : m ≤ 200 * b r := le_trans (Finset.mem_Icc.mp hm).2 (min_le_right _ _)
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqm : q ≤ m := (Finset.mem_Icc.mp hq).2
      let t : ℕ := m + q + (m + 3) / 4
      have hsub_wit : Finset.univ.filter (fun f : Ω => hasBadWitness f r m q) ⊆
          (A.powersetCard m).biUnion (fun A' =>
            ((B_below r).powersetCard q).biUnion (fun B' =>
              ((A' ×ˢ B').powersetCard t).biUnion (fun E =>
                Finset.univ.filter (fun f : Ω => ∀ p ∈ E, (G_of f).Adj p.1 p.2)))) := by
        intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨A', B', E, hA', hB', hAm, hBq, hEsub, hEt, hEadj⟩
        exact Finset.mem_biUnion.mpr ⟨A', Finset.mem_powersetCard.mpr ⟨hA', hAm⟩,
          Finset.mem_biUnion.mpr ⟨B', Finset.mem_powersetCard.mpr ⟨hB', hBq⟩,
            Finset.mem_biUnion.mpr ⟨E, Finset.mem_powersetCard.mpr ⟨hEsub, hEt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ f, hEadj⟩⟩⟩⟩
      have hbr1_pos : (0 : ℝ) < (b (r - 1) : ℝ) := by exact_mod_cast hb_pos (r - 1) (by omega)
      have hcount_mul : ((Finset.univ.filter (fun f : Ω => hasBadWitness f r m q)).card : ℝ) *
          ((b (r - 1) : ℝ) ^ t) ≤
          (A.card.choose m : ℝ) * ((B_below r).card.choose q : ℝ) * ((m * q).choose t : ℝ) * (Fintype.card Ω : ℝ) := by
        have hsum_le : ((Finset.univ.filter (fun f : Ω => hasBadWitness f r m q)).card : ℝ) * ((b (r - 1) : ℝ) ^ t) ≤
            ∑ A' ∈ A.powersetCard m, ∑ B' ∈ (B_below r).powersetCard q, ∑ E ∈ (A' ×ˢ B').powersetCard t,
              ((Finset.univ.filter (fun f : Ω => ∀ p ∈ E, (G_of f).Adj p.1 p.2)).card : ℝ) * ((b (r - 1) : ℝ) ^ t) := by
          have hnat : (Finset.univ.filter (fun f : Ω => hasBadWitness f r m q)).card ≤
              ∑ A' ∈ A.powersetCard m, ∑ B' ∈ (B_below r).powersetCard q, ∑ E ∈ (A' ×ˢ B').powersetCard t,
                (Finset.univ.filter (fun f : Ω => ∀ p ∈ E, (G_of f).Adj p.1 p.2)).card := by
            refine (Finset.card_le_card hsub_wit).trans (Finset.card_biUnion_le.trans ?_)
            refine Finset.sum_le_sum (fun A' _ => Finset.card_biUnion_le.trans ?_)
            exact Finset.sum_le_sum (fun B' _ => Finset.card_biUnion_le)
          have hr_cast : ((Finset.univ.filter (fun f : Ω => hasBadWitness f r m q)).card : ℝ) ≤
              ∑ A' ∈ A.powersetCard m, ∑ B' ∈ (B_below r).powersetCard q, ∑ E ∈ (A' ×ˢ B').powersetCard t,
                ((Finset.univ.filter (fun f : Ω => ∀ p ∈ E, (G_of f).Adj p.1 p.2)).card : ℝ) := by exact_mod_cast hnat
          have hmul := mul_le_mul_of_nonneg_right hr_cast (pow_nonneg (le_of_lt hbr1_pos) t)
          simpa only [Finset.sum_mul] using hmul
        refine hsum_le.trans ?_
        have hinner : ∀ A' ∈ A.powersetCard m, ∀ B' ∈ (B_below r).powersetCard q,
            ∑ E ∈ (A' ×ˢ B').powersetCard t,
              ((Finset.univ.filter (fun f : Ω => ∀ p ∈ E, (G_of f).Adj p.1 p.2)).card : ℝ) * ((b (r - 1) : ℝ) ^ t) ≤
              ((m * q).choose t : ℝ) * (Fintype.card Ω : ℝ) := by
          intro A' hA' B' hB'
          have hA'p := Finset.mem_powersetCard.mp hA'
          have hB'p := Finset.mem_powersetCard.mp hB'
          calc _ ≤ ∑ _E ∈ (A' ×ˢ B').powersetCard t, (Fintype.card Ω : ℝ) :=
                Finset.sum_le_sum (fun E hE => by
                  have hEp := Finset.mem_powersetCard.mp hE
                  rw [← hEp.2]
                  exact hbad_pair_prob r hr A' B' E hA'p.1 hB'p.1 hEp.1)
            _ = (((A' ×ˢ B').powersetCard t).card : ℝ) * (Fintype.card Ω : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((m * q).choose t : ℝ) * (Fintype.card Ω : ℝ) := by
                rw [Finset.card_powersetCard, Finset.card_product, hA'p.2, hB'p.2]
        calc _ ≤ ∑ A' ∈ A.powersetCard m, ∑ _B' ∈ (B_below r).powersetCard q,
              ((m * q).choose t : ℝ) * (Fintype.card Ω : ℝ) :=
              Finset.sum_le_sum (fun A' hA' => Finset.sum_le_sum (fun B' hB' => hinner A' hA' B' hB'))
          _ = (A.card.choose m : ℝ) * ((B_below r).card.choose q : ℝ) * ((m * q).choose t : ℝ) * (Fintype.card Ω : ℝ) := by
              simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring
      -- Bound `(A.card.choose m) * ((B_below r).card.choose q) * ((m * q).choose t) / (b (r - 1)) ^ t ≤ 2^(-1000 * m * r)`!
      let d : ℕ := (m + 3) / 4
      have ht_eq : t = m + q + d := rfl
      have hA_le_n : (A.card : ℝ) ≤ (n : ℝ) := by
        rw [hA_card]; exact_mod_cast Nat.div_le_self n 2
      have hBb_le_n : ((B_below r).card : ℝ) ≤ (n : ℝ) := by
        have : (B_below r).card ≤ n := (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
        exact_mod_cast this
      have hc1 : (A.card.choose m : ℝ) ≤ (3 * (n : ℝ) / (m : ℝ)) ^ m :=
        (choose_le_three_div_pow A.card m (by omega)).trans
          (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) m)
      have hc2 : ((B_below r).card.choose q : ℝ) ≤ (3 * (n : ℝ) / (q : ℝ)) ^ q :=
        (choose_le_three_div_pow (B_below r).card q hq1).trans
          (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) q)
      have hc3 : ((m * q).choose t : ℝ) ≤ (3 * ((m : ℝ) * (q : ℝ)) / (t : ℝ)) ^ t := by
        have := choose_le_three_div_pow (m * q) t (by dsimp [t]; omega)
        push_cast at this; exact this
      -- Simplify product of the 3 binomials: `≤ 3^(m + q + t) * n^(m + q) * m^d`!
      have hprod_ch : (A.card.choose m : ℝ) * ((B_below r).card.choose q : ℝ) * ((m * q).choose t : ℝ) ≤
          (3 : ℝ) ^ (m + q + t) * (n : ℝ) ^ (m + q) * (m : ℝ) ^ d := by
        have hmq_m : (m : ℝ) * (q : ℝ) / (t : ℝ) ≤ (m : ℝ) := by
          rw [div_le_iff₀ (by exact_mod_cast (by dsimp [t]; omega : 0 < t))]
          have : (q : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by dsimp [t]; omega : q ≤ t)
          nlinarith
        have hmq_q : (m : ℝ) * (q : ℝ) / (t : ℝ) ≤ (q : ℝ) := by
          rw [div_le_iff₀ (by exact_mod_cast (by dsimp [t]; omega : 0 < t))]
          have : (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by dsimp [t]; omega : m ≤ t)
          nlinarith
        have hc3' : ((m * q).choose t : ℝ) ≤ (3 : ℝ) ^ t * (m : ℝ) ^ m * (q : ℝ) ^ q * (m : ℝ) ^ d := by
          have h1 : (3 * ((m : ℝ) * (q : ℝ)) / (t : ℝ)) ^ t = (3 : ℝ) ^ t * (((m : ℝ) * (q : ℝ)) / (t : ℝ)) ^ t := by
            rw [mul_div_assoc, mul_pow]
          have h2 : (((m : ℝ) * (q : ℝ)) / (t : ℝ)) ^ t =
              (((m : ℝ) * (q : ℝ)) / (t : ℝ)) ^ m * (((m : ℝ) * (q : ℝ)) / (t : ℝ)) ^ q *
                (((m : ℝ) * (q : ℝ)) / (t : ℝ)) ^ d := by
            rw [ht_eq, pow_add, pow_add]
          have h3 : (((m : ℝ) * (q : ℝ)) / (t : ℝ)) ^ m ≤ (m : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hmq_m m
          have h4 : (((m : ℝ) * (q : ℝ)) / (t : ℝ)) ^ q ≤ (q : ℝ) ^ q := pow_le_pow_left₀ (by positivity) hmq_q q
          have h5 : (((m : ℝ) * (q : ℝ)) / (t : ℝ)) ^ d ≤ (m : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hmq_m d
          have h6 : (((m : ℝ) * (q : ℝ)) / (t : ℝ)) ^ m * (((m : ℝ) * (q : ℝ)) / (t : ℝ)) ^ q *
              (((m : ℝ) * (q : ℝ)) / (t : ℝ)) ^ d ≤ (m : ℝ) ^ m * (q : ℝ) ^ q * (m : ℝ) ^ d :=
            mul_le_mul (mul_le_mul h3 h4 (by positivity) (by positivity)) h5 (by positivity) (by positivity)
          have h7 := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ (3 : ℝ) ^ t by positivity)
          have h8 : (3 : ℝ) ^ t * ((m : ℝ) ^ m * (q : ℝ) ^ q * (m : ℝ) ^ d) =
              (3 : ℝ) ^ t * (m : ℝ) ^ m * (q : ℝ) ^ q * (m : ℝ) ^ d := by ring
          rw [h1, h2] at hc3; linarith
        have hmul12 := mul_le_mul hc1 hc2 (by positivity) (by positivity)
        have hmul123 := mul_le_mul hmul12 hc3' (by positivity) (by positivity)
        have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have hsimp : (3 * (n : ℝ) / (m : ℝ)) ^ m * (3 * (n : ℝ) / (q : ℝ)) ^ q *
            ((3 : ℝ) ^ t * (m : ℝ) ^ m * (q : ℝ) ^ q * (m : ℝ) ^ d) =
            (3 : ℝ) ^ (m + q + t) * (n : ℝ) ^ (m + q) * (m : ℝ) ^ d := by
          rw [div_pow, div_pow, mul_pow, mul_pow, pow_add, pow_add, pow_add]
          field_simp; ring
        linarith
      -- Bound `n / b (r - 1) ≤ 2 * 2^(100^(r - 1))` and `m / b (r - 1) ≤ 400 * 2^(-99 * 100^(r - 1))`!
      have hn_div_br1 : (n : ℝ) / (b (r - 1) : ℝ) ≤ (2 : ℝ) ^ (100 ^ (r - 1) + 1) := by
        rw [div_le_iff₀ hbr1_pos]
        have h1 : n < (b (r - 1) + 1) * 2 ^ (100 ^ (r - 1)) := by
          have := Nat.lt_mul_div_succ n (show 0 < 2 ^ (100 ^ (r - 1)) by positivity)
          dsimp [b]; linarith
        have h2 : b (r - 1) + 1 ≤ 2 * b (r - 1) := by have := hb_pos (r - 1) (by omega); omega
        have h3 : n ≤ b (r - 1) * 2 ^ (100 ^ (r - 1) + 1) := by
          rw [pow_succ]; nlinarith
        have h3_r : (n : ℝ) ≤ (b (r - 1) : ℝ) * (2 : ℝ) ^ (100 ^ (r - 1) + 1) := by exact_mod_cast h3
        linarith
      have hm_div_br1 : (m : ℝ) / (b (r - 1) : ℝ) ≤ (2 : ℝ) ^ (-(99 : ℤ) * (100 ^ (r - 1) : ℤ) + 9) := by
        rw [div_le_iff₀ hbr1_pos]
        have hbr_le : (b r : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ (100 ^ r) := by
          rw [le_div_iff₀ (by positivity)]
          have : b r * 2 ^ (100 ^ r) ≤ n := by dsimp [b]; rw [mul_comm]; exact Nat.mul_div_le n _
          exact_mod_cast this
        have h1 : (m : ℝ) ≤ 200 * ((n : ℝ) / (2 : ℝ) ^ (100 ^ r)) := by
          have : (m : ℝ) ≤ 200 * (b r : ℝ) := by exact_mod_cast hm_br
          linarith
        have h2 : (n : ℝ) ≤ (b (r - 1) : ℝ) * (2 : ℝ) ^ (100 ^ (r - 1) + 1) := by
          rw [div_le_iff₀ hbr1_pos] at hn_div_br1; linarith
        have h3 : (m : ℝ) ≤ 200 * (((b (r - 1) : ℝ) * (2 : ℝ) ^ (100 ^ (r - 1) + 1)) / (2 : ℝ) ^ (100 ^ r)) := by
          have := div_le_div_of_nonneg_right h2 (show (0 : ℝ) ≤ (2 : ℝ) ^ (100 ^ r) by positivity)
          linarith
        have h200 : (200 : ℝ) ≤ (2 : ℝ) ^ (8 : ℤ) := by norm_num
        have hpow_r : (100 ^ r : ℤ) = 100 * (100 ^ (r - 1) : ℤ) := by
          have : 100 ^ r = 100 * 100 ^ (r - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ, mul_comm]
          exact_mod_cast this
        have hrew : (2 : ℝ) ^ (8 : ℤ) * ((2 : ℝ) ^ (100 ^ (r - 1) + 1) / (2 : ℝ) ^ (100 ^ r)) =
            (2 : ℝ) ^ (-(99 : ℤ) * (100 ^ (r - 1) : ℤ) + 9) := by
          rw [← zpow_natCast (2 : ℝ) (100 ^ (r - 1) + 1), ← zpow_natCast (2 : ℝ) (100 ^ r),
            ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; push_cast; rw [hpow_r]; ring
        have h4 : 200 * (((b (r - 1) : ℝ) * (2 : ℝ) ^ (100 ^ (r - 1) + 1)) / (2 : ℝ) ^ (100 ^ r)) ≤
            (2 : ℝ) ^ (8 : ℤ) * (((b (r - 1) : ℝ) * (2 : ℝ) ^ (100 ^ (r - 1) + 1)) / (2 : ℝ) ^ (100 ^ r)) :=
          mul_le_mul_of_nonneg_right h200 (by positivity)
        have h5 : (2 : ℝ) ^ (8 : ℤ) * (((b (r - 1) : ℝ) * (2 : ℝ) ^ (100 ^ (r - 1) + 1)) / (2 : ℝ) ^ (100 ^ r)) =
            (2 : ℝ) ^ (-(99 : ℤ) * (100 ^ (r - 1) : ℤ) + 9) * (b (r - 1) : ℝ) := by
          rw [← hrew]; ring
        linarith
      -- Final exponent arithmetic: `3^(m + q + t) * (n / b_{r-1})^(m + q) * (m / b_{r-1})^d ≤ 2^(-1000 * m * r)`!
      have hratio_le : ((3 : ℝ) ^ (m + q + t) * (n : ℝ) ^ (m + q) * (m : ℝ) ^ d) / ((b (r - 1) : ℝ) ^ t) ≤
          (2 : ℝ) ^ (-(1000 : ℤ) * (m : ℤ) * (r : ℤ)) := by
        have hsplit_div : ((3 : ℝ) ^ (m + q + t) * (n : ℝ) ^ (m + q) * (m : ℝ) ^ d) / ((b (r - 1) : ℝ) ^ t) =
            (3 : ℝ) ^ (m + q + t) * ((n : ℝ) / (b (r - 1) : ℝ)) ^ (m + q) * ((m : ℝ) / (b (r - 1) : ℝ)) ^ d := by
          rw [ht_eq, pow_add, div_pow, div_pow]; ring
        rw [hsplit_div]
        have h3_le : (3 : ℝ) ^ (m + q + t) ≤ (2 : ℝ) ^ (2 * (m + q + t) : ℤ) := by
          rw [show (2 * (m + q + t) : ℤ) = ((2 * (m + q + t) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ 2) _
        have hA_pow : ((n : ℝ) / (b (r - 1) : ℝ)) ^ (m + q) ≤
            (2 : ℝ) ^ (((m + q : ℕ) : ℤ) * ((100 ^ (r - 1) + 1 : ℕ) : ℤ)) := by
          have h1 := pow_le_pow_left₀ (by positivity) hn_div_br1 (m + q)
          rw [← pow_mul, ← zpow_natCast (2 : ℝ) ((100 ^ (r - 1) + 1) * (m + q))] at h1
          have heq : (((100 ^ (r - 1) + 1) * (m + q) : ℕ) : ℤ) = ((m + q : ℕ) : ℤ) * ((100 ^ (r - 1) + 1 : ℕ) : ℤ) := by
            push_cast; ring
          rwa [heq] at h1
        have hB_pow : ((m : ℝ) / (b (r - 1) : ℝ)) ^ d ≤
            (2 : ℝ) ^ ((d : ℤ) * (-(99 : ℤ) * (100 ^ (r - 1) : ℤ) + 9)) := by
          have h1 := pow_le_pow_left₀ (by positivity) hm_div_br1 d
          rw [← zpow_natCast ((2 : ℝ) ^ (-(99 : ℤ) * (100 ^ (r - 1) : ℤ) + 9)) d, ← zpow_mul,
            mul_comm (-(99 : ℤ) * (100 ^ (r - 1) : ℤ) + 9) (d : ℤ)] at h1
          exact h1
        have hmul_all := mul_le_mul (mul_le_mul h3_le hA_pow (by positivity) (by positivity)) hB_pow (by positivity) (by positivity)
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at hmul_all
        refine hmul_all.trans (zpow_le_zpow_right₀ (by norm_num) ?_)
        -- Exponent check: `2 * (m + q + t) + (m + q) * (100^(r-1) + 1) + d * (-99 * 100^(r-1) + 9) ≤ -1000 * m * r`!
        have h100_big : 1000 * (r : ℤ) ≤ (100 ^ (r - 1) : ℤ) := by
          have hnat : ∀ u : ℕ, 2 ≤ u → 1000 * (u + 1) ≤ 100 ^ u := by
            intro u hu
            obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hu
            induction j with
            | zero => norm_num
            | succ j ih =>
              have h1 := ih (by omega)
              calc 1000 * (2 + (j + 1) + 1) ≤ 100 * (1000 * (2 + j + 1)) := by omega
                _ ≤ 100 * 100 ^ (2 + j) := Nat.mul_le_mul_left 100 h1
                _ = 100 ^ (2 + (j + 1)) := by rw [← add_assoc, pow_succ, mul_comm]
          have h1 := hnat (r - 1) (by omega)
          have h2 : r - 1 + 1 = r := by omega
          rw [h2] at h1; exact_mod_cast h1
        have hd_ge : (m : ℤ) ≤ 4 * (d : ℤ) := by dsimp [d]; omega
        have hd_le : (d : ℤ) ≤ (m : ℤ) := by dsimp [d]; omega
        have hmq_le : ((m + q : ℕ) : ℤ) ≤ 2 * (m : ℤ) := by push_cast; omega
        have ht_le : (t : ℤ) ≤ 3 * (m : ℤ) := by dsimp [t]; omega
        have hP_ge : (10000 : ℤ) ≤ (100 ^ (r - 1) : ℤ) := by
          have : 100 ^ 2 ≤ 100 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast this
        have h1 : 4 * (2 * ((m + q + t : ℕ) : ℤ) + ((m + q : ℕ) : ℤ) * ((100 ^ (r - 1) + 1 : ℕ) : ℤ) +
            (d : ℤ) * (-(99 : ℤ) * (100 ^ (r - 1) : ℤ) + 9)) ≤
            4 * (-(1000 : ℤ) * (m : ℤ) * (r : ℤ)) := by
          push_cast
          have hP_pos : (0 : ℤ) ≤ (100 ^ (r - 1) : ℤ) := by positivity
          have hm_pos : (0 : ℤ) ≤ (m : ℤ) := by positivity
          nlinarith
        omega
      have hdiv_cnt : ((Finset.univ.filter (fun f : Ω => hasBadWitness f r m q)).card : ℝ) ≤
          ((A.card.choose m : ℝ) * ((B_below r).card.choose q : ℝ) * ((m * q).choose t : ℝ)) /
            ((b (r - 1) : ℝ) ^ t) * (Fintype.card Ω : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hbr1_pos t)]
        exact hcount_mul
      have hdiv2 := div_le_div_of_nonneg_right hprod_ch (pow_nonneg (le_of_lt hbr1_pos) t)
      have hfin := hdiv_cnt.trans (mul_le_mul_of_nonneg_right (hdiv2.trans hratio_le) (Nat.cast_nonneg _))
      linarith
    -- Sum `2^(-1000 * m * r)` over `q ∈ Icc 1 m`, `m ≥ 3`, `r ≥ 3` → `< 1 * |Ω|`!
    have hsum_lt1 : ∑ r ∈ Finset.Icc 3 J, ∑ m ∈ Finset.Icc 3 (min n (200 * b r)),
        ∑ _q ∈ Finset.Icc 1 m, (2 : ℝ) ^ (-(1000 : ℤ) * (m : ℤ) * (r : ℤ)) < 1 := by
      -- For each `r ≥ 3` and `m ≥ 3`: `m * 2^(-1000 * m * r) ≤ (1/2)^m * (1/2)^r`!
      have hinner_m : ∀ r ∈ Finset.Icc 3 J, ∀ m ∈ Finset.Icc 3 (min n (200 * b r)),
          ∑ _q ∈ Finset.Icc 1 m, (2 : ℝ) ^ (-(1000 : ℤ) * (m : ℤ) * (r : ℤ)) ≤
            ((1 / 2 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ m) := by
        intro r hr m hm
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub]
        have hr3 : 3 ≤ r := (Finset.mem_Icc.mp hr).1
        have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_le_2m : (m : ℝ) ≤ (2 : ℝ) ^ (m : ℤ) := by
          rw [zpow_natCast]; exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
        have h1 : (m : ℝ) * (2 : ℝ) ^ (-(1000 : ℤ) * (m : ℤ) * (r : ℤ)) ≤
            (2 : ℝ) ^ ((m : ℤ) + -(1000 : ℤ) * (m : ℤ) * (r : ℤ)) := by
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          exact mul_le_mul_of_nonneg_right hm_le_2m (by positivity)
        have h2 : ((1 / 2 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ m) = (2 : ℝ) ^ (-((r : ℤ) + (m : ℤ))) := by
          rw [one_div, inv_pow, inv_pow, ← zpow_natCast (2 : ℝ) r, ← zpow_natCast (2 : ℝ) m,
            ← zpow_neg, ← zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; ring
        rw [h2]
        exact h1.trans (zpow_le_zpow_right₀ (by norm_num) (by nlinarith))
      have hgeom_half : ∀ a b : ℕ, ∑ i ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ i ≤ 2 * (1 / 2 : ℝ) ^ a := by
        intro a b
        by_cases hab : b < a
        · rw [Finset.Icc_eq_empty (by omega)]; simp
        push Not at hab
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction k generalizing a with
        | zero => simp
        | succ k ih =>
          have hsplit : Finset.Icc a (a + (k + 1)) = insert a (Finset.Icc (a + 1) ((a + 1) + k)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have hih := ih (a + 1) (by omega)
          rw [pow_succ] at hih
          linarith
      calc ∑ r ∈ Finset.Icc 3 J, ∑ m ∈ Finset.Icc 3 (min n (200 * b r)),
            ∑ _q ∈ Finset.Icc 1 m, (2 : ℝ) ^ (-(1000 : ℤ) * (m : ℤ) * (r : ℤ))
          ≤ ∑ r ∈ Finset.Icc 3 J, ∑ m ∈ Finset.Icc 3 (min n (200 * b r)),
              ((1 / 2 : ℝ) ^ r) * ((1 / 2 : ℝ) ^ m) :=
            Finset.sum_le_sum (fun r hr => Finset.sum_le_sum (fun m hm => hinner_m r hr m hm))
        _ = ∑ r ∈ Finset.Icc 3 J, ((1 / 2 : ℝ) ^ r) * ∑ m ∈ Finset.Icc 3 (min n (200 * b r)), (1 / 2 : ℝ) ^ m := by
            refine Finset.sum_congr rfl (fun r _ => (Finset.mul_sum _ _ _).symm)
        _ ≤ ∑ r ∈ Finset.Icc 3 J, ((1 / 2 : ℝ) ^ r) * (2 * (1 / 2 : ℝ) ^ 3) :=
            Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hgeom_half 3 _) (by positivity))
        _ = (2 * (1 / 2 : ℝ) ^ 3) * ∑ r ∈ Finset.Icc 3 J, (1 / 2 : ℝ) ^ r := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ (2 * (1 / 2 : ℝ) ^ 3) * (2 * (1 / 2 : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left (hgeom_half 3 J) (by positivity)
        _ < 1 := by norm_num
    have hΩ_r_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hΩ_pos
    calc (badΩ.card : ℝ)
        ≤ ∑ r ∈ Finset.Icc 3 J, ∑ m ∈ Finset.Icc 3 (min n (200 * b r)), ∑ q ∈ Finset.Icc 1 m,
            ((Finset.univ.filter (fun f : Ω => hasBadWitness f r m q)).card : ℝ) := hcard_union
      _ ≤ ∑ r ∈ Finset.Icc 3 J, ∑ m ∈ Finset.Icc 3 (min n (200 * b r)), ∑ _q ∈ Finset.Icc 1 m,
            (Fintype.card Ω : ℝ) * (2 : ℝ) ^ (-(1000 : ℤ) * (m : ℤ) * (r : ℤ)) :=
          Finset.sum_le_sum (fun r hr => Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun q hq => hterm_bd r hr m hm q hq)))
      _ = (Fintype.card Ω : ℝ) * ∑ r ∈ Finset.Icc 3 J, ∑ m ∈ Finset.Icc 3 (min n (200 * b r)),
            ∑ _q ∈ Finset.Icc 1 m, (2 : ℝ) ^ (-(1000 : ℤ) * (m : ℤ) * (r : ℤ)) := by
          simp only [← Finset.mul_sum]
      _ < (Fintype.card Ω : ℝ) * 1 := mul_lt_mul_of_pos_left hsum_lt1 hΩ_r_pos
      _ = (Fintype.card Ω : ℝ) := mul_one _
  -- Step 7: Pick `f ∉ badΩ`!
  have hex_good : ∃ f : Ω, f ∉ badΩ := by
    by_contra hall; push Not at hall
    have heq : badΩ = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have : (badΩ.card : ℝ) = (Fintype.card Ω : ℝ) := by rw [heq, Finset.card_univ]
    linarith
  obtain ⟨f, hf⟩ := hex_good
  refine ⟨G_of f, inferInstance, hG_edges f, fun k hk3 hreg => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, k, hk3, hreg⟩)⟩

/-- **Erdős Problem #182 (Erdős–Sauer Problem — Full Resolution):**
1. **Upper bound (Janzer–Sudakov 2023):** For every `k ≥ 1`, there exists `C > 0` such that every
   `n`-vertex graph (`n ≥ 4`) with at least `C * n * log (log n)` edges contains a `k`-regular subgraph.
2. **Matching lower bound (Pyber–Rödl–Szemerédi 1995):** There exists `c > 0` such that for all
   sufficiently large `n`, there is an `n`-vertex graph with at least `c * n * log (log n)` edges
   containing NO `k`-regular subgraph for ANY `k ≥ 3`. -/
theorem erdos_182 :
    (∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 4 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        C * (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (G.edgeFinset.card : ℝ) →
        HasKRegularSubgraph G k) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        c * (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (G.edgeFinset.card : ℝ) ∧
        ∀ k : ℕ, 3 ≤ k → ¬ HasKRegularSubgraph G k) := by
  refine ⟨?_, prs_lower_bound⟩
  intro k hk
  obtain ⟨C, hCpos, hJS⟩ := janzer_sudakov k hk
  refine ⟨C, hCpos, ?_⟩
  intro n hn G _ hedges
  have hΔ : ∀ v : Fin n, G.degree v ≤ n := fun v =>
    (G.degree_lt_card_verts v).le.trans (by simp)
  have havg : C * Real.log (Real.log (n : ℝ)) * (Fintype.card (Fin n) : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    rw [Fintype.card_fin]
    have hnn : 0 ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
    linarith
  exact hJS G n (by omega) (by rw [Fintype.card_fin]; omega) hΔ havg

end JSP000176
