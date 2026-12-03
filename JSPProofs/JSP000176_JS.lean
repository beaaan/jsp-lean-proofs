import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import JSPProofs.JSP000176_AFK
import JSPProofs.JSP000176_Reg

/-!
# JSP-000176 Module 3 — Janzer–Sudakov Regularization Engine (`[JS23]` Sections 3–5)

This module formalizes the full Janzer–Sudakov regularization pipeline (`arXiv:2204.12455`),
coupled with CJMM's `regular_subgraph_in_almost_regular` (`JSP000176_Reg`):
- **Section 1:** Kővári–Sós–Turán codegree cleaning (`large_degrees_force_Kkk`, `clean_large_codegrees`).
- **Section 2:** Almost-biregular graphs (`IsAlmostBiregular`), `find_nearly_reg_subgraph`,
  iterated `L`-reduction (`almost_bireg_to_regular`).
- **Section 3:** Key random regularization lemma (`random_regularization`), iterated key lemma
  (`iterated_key_lemma`), small-codegree & `K_{k,k}`-free corollaries, and the main theorem
  `janzer_sudakov_core`.
-/

namespace JSP000176

open scoped BigOperators

/-! ## Section 1: Kővári–Sós–Turán Codegree Cleaning (`[JS23]` Lemmas 3.1 & 3.2) -/

/-- Helper: power-mean inequality `(∑ i ∈ T, a i)^k ≤ |T|^(k-1) * ∑ i ∈ T, (a i)^k` for `a i ≥ 0`, `k ≥ 1`. -/
lemma pow_sum_le_card_mul_sum_pow_real {ι : Type*} (T : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ T, 0 ≤ a i) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ T, a i) ^ k ≤ (T.card : ℝ) ^ (k - 1) * ∑ i ∈ T, (a i) ^ k := by
  by_cases hT : T = ∅
  · subst hT; simp [zero_pow (by omega : k ≠ 0)]
  · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT
    have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hTne
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ k) := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
      simp only [Set.mem_Ici] at hx hy
      simp only [smul_eq_mul]
      clear hk
      induction k with
      | zero => simp [hab]
      | succ m ih =>
        have hbase : 0 ≤ a * x + b * y := by positivity
        have hstep := mul_le_mul_of_nonneg_left ih hbase
        have hdiff : (a * x ^ (m + 1) + b * y ^ (m + 1)) - (a * x + b * y) * (a * x ^ m + b * y ^ m) =
            a * b * ((x - y) * (x ^ m - y ^ m)) := by
          have hb_eq : b = 1 - a := by linarith
          subst hb_eq; ring
        have hmono : 0 ≤ (x - y) * (x ^ m - y ^ m) := by
          rcases le_total x y with hxy | hyx
          · have hpm : x ^ m ≤ y ^ m := pow_le_pow_left₀ hx hxy m
            nlinarith
          · have hpm : y ^ m ≤ x ^ m := pow_le_pow_left₀ hy hyx m
            nlinarith
        have hab_nn : 0 ≤ a * b * ((x - y) * (x ^ m - y ^ m)) := mul_nonneg (mul_nonneg ha hb) hmono
        rw [pow_succ']
        linarith
    let w : ι → ℝ := fun _ => (T.card : ℝ)⁻¹
    have hw_nn : ∀ i ∈ T, 0 ≤ w i := fun _ _ => inv_nonneg.mpr (le_of_lt hTpos)
    have hw_sum : ∑ i ∈ T, w i = 1 := by
      dsimp [w]; rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hTpos)]
    have hj := hconv.map_sum_le hw_nn hw_sum (fun i hi => Set.mem_Ici.mpr (ha i hi))
    simp only [smul_eq_mul, w, ← Finset.mul_sum] at hj
    rw [mul_pow, inv_pow] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (pow_nonneg (le_of_lt hTpos) k)
    have hlhs : (T.card : ℝ) ^ k * (((T.card : ℝ) ^ k)⁻¹ * (∑ i ∈ T, a i) ^ k) = (∑ i ∈ T, a i) ^ k := by
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (pow_pos hTpos k)), one_mul]
    have hrhs : (T.card : ℝ) ^ k * ((T.card : ℝ)⁻¹ * ∑ i ∈ T, a i ^ k) =
        (T.card : ℝ) ^ (k - 1) * ∑ i ∈ T, a i ^ k := by
      have hpow : (T.card : ℝ) ^ k = (T.card : ℝ) ^ (k - 1) * (T.card : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [hpow, mul_assoc, ← mul_assoc (T.card : ℝ), mul_inv_cancel₀ (ne_of_gt hTpos), one_mul]
    linarith

/-- Helper: `(max 0 (d - (k - 1)))^k ≤ k! * d.choose k` for `d, k : ℕ`, `k ≥ 1`. -/
lemma max_sub_pow_le_factorial_mul_choose (d k : ℕ) :
    (max (0 : ℝ) ((d : ℝ) - ((k - 1 : ℕ) : ℝ))) ^ k ≤ (Nat.factorial k : ℝ) * (d.choose k : ℝ) := by
  by_cases hdk : d < k
  · have hle : (d : ℝ) - ((k - 1 : ℕ) : ℝ) ≤ 0 := by
      have : d ≤ k - 1 := by omega
      have h1 : (d : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    rw [max_eq_left hle]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [zero_pow hk0]; positivity
  · push Not at hdk
    have hge : 0 ≤ (d : ℝ) - ((k - 1 : ℕ) : ℝ) := by
      have : k - 1 ≤ d := by omega
      have h1 : ((k - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
      linarith
    rw [max_eq_right hge]
    have hnat : (d - (k - 1)) ^ k ≤ Nat.factorial k * d.choose k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      -- Prove `(d - (k - 1))^m ≤ d.descFactorial m` for all `m ≤ k` by induction on `m`!
      have hdesc : ∀ m : ℕ, m ≤ k → (d - (k - 1)) ^ m ≤ d.descFactorial m := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [pow_succ, Nat.descFactorial_succ]
          have h1 : d - (k - 1) ≤ d - m := by omega
          have h2 := ih (by omega)
          calc (d - (k - 1)) ^ m * (d - (k - 1))
              ≤ d.descFactorial m * (d - m) := Nat.mul_le_mul h2 h1
            _ = (d - m) * d.descFactorial m := mul_comm _ _
      exact hdesc k le_rfl
    have hcast : ((d - (k - 1) : ℕ) : ℝ) = (d : ℝ) - ((k - 1 : ℕ) : ℝ) := Nat.cast_sub (by omega)
    rw [← hcast]
    exact_mod_cast hnat

/-- Helper: `2^(∑ i ∈ s, f i) = ∏ i ∈ s, 2^(f i)` for `f : ι → ℤ`. -/
lemma zpow_sum_two {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    (2 : ℝ) ^ (∑ i ∈ s, f i) = ∏ i ∈ s, (2 : ℝ) ^ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ih]

/-- Helper: if `1 ≤ a` and `2 ^ a ≤ r`, then `a ≤ Nat.clog 2 r`. -/
lemma le_clog_of_pow_le {a r : ℕ} (ha : 1 ≤ a) (h : 2 ^ a ≤ r) : a ≤ Nat.clog 2 r := by
  by_contra hlt; push Not at hlt
  have hle : Nat.clog 2 r ≤ a - 1 := by omega
  have hr : r ≤ 2 ^ (a - 1) := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mp hle
  have hlt2 : 2 ^ (a - 1) < 2 ^ a := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- Sum of degrees over the left part of a bipartite graph equals the number of edges. -/
lemma bipartite_sum_degrees_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hbip : IsBipartiteOn G A B) :
    ∑ u ∈ A, G.degree u = G.edgeFinset.card := by
  classical
  by_cases hA0 : A = ∅
  · subst hA0
    have hE0 : G.edgeFinset = ∅ := by
      ext e; simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with
      | _ x y =>
        intro hadj; rcases hbip.2 x y hadj with ⟨h, _⟩ | ⟨_, h⟩ <;> exact Finset.notMem_empty _ h
    simp [hE0]
  obtain ⟨v₀, _⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
  have h1 : ∀ u ∈ A, G.degree u = (G.edgeFinset.filter (fun e => u ∈ e)).card := by
    intro u _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v _ => s(u, v)) ?_ ?_ ?_
    · intro v hv; exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hv), by simp⟩
    · intro v₁ _ v₂ h2 heq
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exfalso; exact G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp h2) h
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, hue⟩
      refine ⟨Sym2.Mem.other hue, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, Sym2.other_spec hue⟩
      change s(u, Sym2.Mem.other hue) ∈ G.edgeSet
      rw [← SimpleGraph.mem_edgeFinset, Sym2.other_spec hue]; exact heE
  rw [Finset.sum_congr rfl h1]
  have huniq : ∀ e ∈ G.edgeFinset, ∃! u ∈ A, u ∈ e := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rcases hbip.2 x y (SimpleGraph.mem_edgeFinset.mp he) with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
      · refine ⟨x, ⟨hxA, by simp⟩, fun z ⟨hzA, hze⟩ => ?_⟩
        rw [Sym2.mem_iff] at hze; rcases hze with rfl | rfl; rfl
        exact absurd hyB (Finset.disjoint_left.mp hbip.1 hzA)
      · refine ⟨y, ⟨hyA, by simp⟩, fun z ⟨hzA, hze⟩ => ?_⟩
        rw [Sym2.mem_iff] at hze; rcases hze with rfl | rfl
        · exact absurd hxB (Finset.disjoint_left.mp hbip.1 hzA)
        · rfl
  let proj (e : Sym2 V) : V := if h : e ∈ G.edgeFinset then (huniq e h).choose else v₀
  have hmaps : ∀ e ∈ G.edgeFinset, proj e ∈ A := fun e he => by
    dsimp [proj]; simp only [he, ↓reduceDIte]; exact (huniq e he).choose_spec.1.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  congr 1; ext e; simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, hue⟩; refine ⟨he, ?_⟩
    dsimp [proj]; simp only [he, ↓reduceDIte]; exact (huniq e he).choose_spec.2 u ⟨hu, hue⟩ |>.symm
  · rintro ⟨he, hpe⟩; refine ⟨he, ?_⟩
    dsimp [proj] at hpe; simp only [he, ↓reduceDIte] at hpe; rw [← hpe]; exact (huniq e he).choose_spec.1.2

lemma bipartite_sum_degrees_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V} (hbip : IsBipartiteOn G A B) :
    ∑ v ∈ B, G.degree v = G.edgeFinset.card :=
  bipartite_sum_degrees_left G ⟨hbip.1.symm, fun x y h => (hbip.2 x y h).symm⟩

/-- **Kővári–Sós–Turán Degree Lemma (`[JS23]` Lemma 3.1):**
If a bipartite graph `H` on `(S, T)` has NO `k`-regular subgraph (`k ≥ 1`) and every `u ∈ S`
satisfies `(2 * k^2)^k * |T|^(k - 1) ≤ (H.degree u)^k`, then `H.edgeFinset.card ≤ 2 * k * T.card`. -/
lemma large_degrees_force_Kkk {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S T : Finset V)
    (hbip : IsBipartiteOn H S T) (k : ℕ) (hk : 1 ≤ k)
    (hno_kreg : ¬ HasKRegularSubgraph H k)
    (hdegS : ∀ u ∈ S, (2 * (k : ℝ) ^ 2) ^ k * (T.card : ℝ) ^ (k - 1) ≤ (H.degree u : ℝ) ^ k) :
    H.edgeFinset.card ≤ 2 * k * T.card := by
  classical
  by_contra hgt
  push Not at hgt
  have hTpos : 0 < T.card := by
    by_contra h0; have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
    have hE0 : H.edgeFinset = ∅ := by
      ext e; simp only [SimpleGraph.mem_edgeFinset, Finset.notMem_empty, iff_false]
      induction e using Sym2.ind with
      | _ u v =>
        intro hadj; rcases hbip.2 u v hadj with ⟨_, h⟩ | ⟨h, _⟩ <;> rw [hT0] at h <;> exact Finset.notMem_empty _ h
    rw [hE0] at hgt; simp at hgt
  -- Count `e = H.edgeFinset.card = ∑ u ∈ S, H.degree u = ∑ v ∈ T, H.degree v`!
  have hsum_S : ∑ u ∈ S, H.degree u = H.edgeFinset.card := bipartite_sum_degrees_left H hbip
  have hsum_T : ∑ v ∈ T, H.degree v = H.edgeFinset.card := bipartite_sum_degrees_right H hbip
  -- Step 1: Lower-bound `(e(H) / 2)^k ≥ (k^2)^k * |S|^k * |T|^(k - 1)` from `hdegS`!
  have he_pow_ge : ((k : ℝ) ^ 2) ^ k * (S.card : ℝ) ^ k * (T.card : ℝ) ^ (k - 1) ≤ ((H.edgeFinset.card : ℝ) / 2) ^ k := by
    have hdeg_lb : ∀ u ∈ S, (2 * (k : ℝ) ^ 2) * ((T.card : ℝ) ^ (k - 1)) ^ ((1 : ℝ) / (k : ℝ)) ≤ (H.degree u : ℝ) := by
      intro u hu
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have h1 := hdegS u hu
      have hlhs_nn : 0 ≤ (2 * (k : ℝ) ^ 2) * ((T.card : ℝ) ^ (k - 1)) ^ ((1 : ℝ) / (k : ℝ)) := by positivity
      have hpow_eq : ((2 * (k : ℝ) ^ 2) * ((T.card : ℝ) ^ (k - 1)) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
          (2 * (k : ℝ) ^ 2) ^ k * (T.card : ℝ) ^ (k - 1) := by
        rw [mul_pow, ← Real.rpow_natCast (((T.card : ℝ) ^ (k - 1)) ^ ((1 : ℝ) / (k : ℝ))), ← Real.rpow_mul (pow_nonneg (Nat.cast_nonneg _) _), one_div_mul_cancel (ne_of_gt hk_pos), Real.rpow_one]
      by_contra hlt; push Not at hlt
      have hpow_lt := pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by omega : k ≠ 0)
      linarith
    have hsum_ge := Finset.sum_le_sum hdeg_lb
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
    have hsum_eq_r : (∑ u ∈ S, (H.degree u : ℝ)) = (H.edgeFinset.card : ℝ) := by exact_mod_cast hsum_S
    rw [hsum_eq_r] at hsum_ge
    have hdiv2 : (k : ℝ) ^ 2 * (S.card : ℝ) * ((T.card : ℝ) ^ (k - 1)) ^ ((1 : ℝ) / (k : ℝ)) ≤ (H.edgeFinset.card : ℝ) / 2 := by
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hdiv2 k
    have hlhs_eq : ((k : ℝ) ^ 2 * (S.card : ℝ) * ((T.card : ℝ) ^ (k - 1)) ^ ((1 : ℝ) / (k : ℝ))) ^ k =
        ((k : ℝ) ^ 2) ^ k * (S.card : ℝ) ^ k * (T.card : ℝ) ^ (k - 1) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (((T.card : ℝ) ^ (k - 1)) ^ ((1 : ℝ) / (k : ℝ))), ← Real.rpow_mul (pow_nonneg (Nat.cast_nonneg _) _),
        one_div_mul_cancel (ne_of_gt hk_pos), Real.rpow_one]
    linarith
  -- Step 2: Upper-bound `(e(H) / 2)^k ≤ |T|^(k - 1) * k! * ∑ v ∈ T, (H.degree v).choose k`!
  have he_pow_le : ((H.edgeFinset.card : ℝ) / 2) ^ k ≤
      (T.card : ℝ) ^ (k - 1) * (Nat.factorial k : ℝ) * ∑ v ∈ T, ((H.degree v).choose k : ℝ) := by
    let y : V → ℝ := fun v => max 0 ((H.degree v : ℝ) - ((k - 1 : ℕ) : ℝ))
    have hy_sum : (H.edgeFinset.card : ℝ) / 2 ≤ ∑ v ∈ T, y v := by
      have h1 : ∑ v ∈ T, ((H.degree v : ℝ) - ((k - 1 : ℕ) : ℝ)) ≤ ∑ v ∈ T, y v :=
        Finset.sum_le_sum (fun v _ => le_max_right _ _)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
      have hT_r : (∑ v ∈ T, (H.degree v : ℝ)) = (H.edgeFinset.card : ℝ) := by exact_mod_cast hsum_T
      have hgt_r : 2 * (k : ℝ) * (T.card : ℝ) < (H.edgeFinset.card : ℝ) := by exact_mod_cast hgt
      have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have hT_nn : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hpow1 := pow_le_pow_left₀ (by positivity) hy_sum k
    have hpm := pow_sum_le_card_mul_sum_pow_real T y (fun v _ => le_max_left _ _) hk
    have hchoose : ∑ v ∈ T, (y v) ^ k ≤ (Nat.factorial k : ℝ) * ∑ v ∈ T, ((H.degree v).choose k : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun v _ => max_sub_pow_le_factorial_mul_choose (H.degree v) k)
    have hTpow_nn : (0 : ℝ) ≤ (T.card : ℝ) ^ (k - 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hchoose hTpow_nn]
  -- Step 3: Deduce `k * S.card.choose k ≤ ∑ v ∈ T, (H.degree v).choose k` (strictly `> (k - 1) * S.card.choose k`)!
  have hS_pos : 0 < S.card := by
    by_contra h0; have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hS0] at hsum_S; simp at hsum_S; omega
  have hS_ge_k : k ≤ S.card := by
    obtain ⟨u₀, hu0⟩ := Finset.card_pos.mp hS_pos
    have h1 := hdegS u₀ hu0
    have h2 : (H.degree u₀ : ℝ) ≤ (T.card : ℝ) := by
      have hsub : H.neighborFinset u₀ ⊆ T := fun v hv => by
        rcases hbip.2 u₀ v ((SimpleGraph.mem_neighborFinset _ _ _).mp hv) with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h (Finset.disjoint_left.mp hbip.1 hu0)
      exact_mod_cast (by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub)
    -- Wait: we only need `S.card.choose k * k! ≤ S.card ^ k`, which holds ALWAYS (even if `S.card < k`!),
    -- and `(k^2)^k * S.card^k > 0` forces `∑ v ∈ T, (H.degree v).choose k > 0`, which forces `S.card ≥ k`!
    by_contra hlt; push Not at hlt
    have hzero : ∑ v ∈ T, ((H.degree v).choose k : ℝ) = 0 := by
      refine Finset.sum_eq_zero (fun v hv => ?_)
      have hdeg_le : H.degree v ≤ S.card := by
        have hsub : H.neighborFinset v ⊆ S := fun u hu => by
          rcases hbip.2 v u ((SimpleGraph.mem_neighborFinset _ _ _).mp hu) with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h (Finset.disjoint_right.mp hbip.1 hv)
          · exact h
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub
      rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt hdeg_le hlt)]; simp
    rw [hzero, mul_zero] at he_pow_le
    have hlhs_pos : 0 < ((k : ℝ) ^ 2) ^ k * (S.card : ℝ) ^ k * (T.card : ℝ) ^ (k - 1) := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
      have : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTpos
      positivity
    linarith
  have hsum_gt : (k - 1) * S.card.choose k < ∑ v ∈ T, (H.degree v).choose k := by
    have hTpow_pos : (0 : ℝ) < (T.card : ℝ) ^ (k - 1) := by
      have : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTpos
      positivity
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hch_le : (Nat.factorial k : ℝ) * (S.card.choose k : ℝ) ≤ (S.card : ℝ) ^ k := by
      have hnat : Nat.factorial k * S.card.choose k ≤ S.card ^ k := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow S.card k
      exact_mod_cast hnat
    have hk_le_k2k : (k : ℝ) ≤ ((k : ℝ) ^ 2) ^ k := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      calc (k : ℝ) ≤ ((k : ℝ) ^ 2) ^ 1 := by simpa using h1
        _ ≤ ((k : ℝ) ^ 2) ^ k := pow_le_pow_right₀ (by nlinarith) hk
    have hch_pos : (0 : ℝ) < (S.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hS_ge_k
    have h1 : (k : ℝ) * (Nat.factorial k : ℝ) * (S.card.choose k : ℝ) * (T.card : ℝ) ^ (k - 1) ≤
        ((k : ℝ) ^ 2) ^ k * (S.card : ℝ) ^ k * (T.card : ℝ) ^ (k - 1) := by
      have hmul := mul_le_mul hk_le_k2k hch_le (by positivity) (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hTpow_pos)
      linarith
    have h2 : (k : ℝ) * (S.card.choose k : ℝ) ≤ ∑ v ∈ T, ((H.degree v).choose k : ℝ) := by
      have hden : 0 < (T.card : ℝ) ^ (k - 1) * (Nat.factorial k : ℝ) := mul_pos hTpow_pos hfac_pos
      nlinarith
    have hlt_r : ((k - 1 : ℕ) : ℝ) * (S.card.choose k : ℝ) < ∑ v ∈ T, ((H.degree v).choose k : ℝ) := by
      have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
      rw [hksub]; nlinarith
    exact_mod_cast hlt_r
  -- Step 4: Double-count pairs `(R, v)` with `R ∈ S.powersetCard k`, `v ∈ T`, `R ⊆ H.neighborFinset v`!
  have hdouble : ∑ R ∈ S.powersetCard k, (T.filter (fun v => R ⊆ H.neighborFinset v)).card =
      ∑ v ∈ T, (H.degree v).choose k := by
    calc ∑ R ∈ S.powersetCard k, (T.filter (fun v => R ⊆ H.neighborFinset v)).card
        = ∑ R ∈ S.powersetCard k, ∑ v ∈ T, if R ⊆ H.neighborFinset v then 1 else 0 :=
          Finset.sum_congr rfl (fun R _ => by rw [Finset.card_filter])
      _ = ∑ v ∈ T, ∑ R ∈ S.powersetCard k, if R ⊆ H.neighborFinset v then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ T, (H.degree v).choose k := by
          refine Finset.sum_congr rfl (fun v hv => ?_)
          rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_powersetCard]
          congr 1; ext R
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨_, hcard⟩, hsub⟩; exact ⟨hsub, hcard⟩
          · rintro ⟨hsub, hcard⟩
            refine ⟨⟨fun u hu => ?_, hcard⟩, hsub⟩
            rcases hbip.2 v u ((SimpleGraph.mem_neighborFinset _ _ _).mp (hsub hu)) with ⟨hvS, _⟩ | ⟨_, huS⟩
            · exact absurd hvS (Finset.disjoint_right.mp hbip.1 hv)
            · exact huS
  rw [← hdouble, ← Finset.card_powersetCard k S] at hsum_gt
  -- By pigeonhole, ∃ `R ∈ S.powersetCard k` with `k ≤ (T.filter (fun v => R ⊆ H.neighborFinset v)).card`!
  have hex_R : ∃ R ∈ S.powersetCard k, k ≤ (T.filter (fun v => R ⊆ H.neighborFinset v)).card := by
    by_contra hall; push Not at hall
    have hle : ∑ R ∈ S.powersetCard k, (T.filter (fun v => R ⊆ H.neighborFinset v)).card ≤
        ∑ _R ∈ S.powersetCard k, (k - 1) := Finset.sum_le_sum (fun R hR => by have := hall R hR; omega)
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hle; omega
  obtain ⟨R, hRmem, hT_ge⟩ := hex_R
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hT_ge
  -- `R ∪ Q` induces a complete bipartite `K_{k, k}` (which is a `k`-regular subgraph of `H`), contradicting `hno_kreg`!
  apply hno_kreg
  have hRsubS : R ⊆ S := (Finset.mem_powersetCard.mp hRmem).1
  have hRcard : R.card = k := (Finset.mem_powersetCard.mp hRmem).2
  have hQsubT : Q ⊆ T := hQsub.trans (Finset.filter_subset _ _)
  have hdisj_RQ : Disjoint R Q := hbip.1.mono hRsubS hQsubT
  let K : SimpleGraph V :=
    { Adj := fun u v => (u ∈ R ∧ v ∈ Q) ∨ (u ∈ Q ∧ v ∈ R)
      symm := ⟨fun _ _ h => h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun u h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Finset.disjoint_left.mp hdisj_RQ h1 h2; exact Finset.disjoint_left.mp hdisj_RQ h2 h1⟩ }
  refine ⟨R ∪ Q, K, inferInstance, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_pos.mp (by omega : 0 < R.card)).mono Finset.subset_union_left
  · intro u v hadj
    rcases hadj with ⟨huR, hvQ⟩ | ⟨huQ, hvR⟩
    · exact H.symm.symm _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp ((Finset.mem_filter.mp (hQsub hvQ)).2 huR))
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mp ((Finset.mem_filter.mp (hQsub huQ)).2 hvR)
  · intro u v hadj
    rcases hadj with ⟨huR, hvQ⟩ | ⟨huQ, hvR⟩
    · exact ⟨Finset.mem_union_left Q huR, Finset.mem_union_right R hvQ⟩
    · exact ⟨Finset.mem_union_right R huQ, Finset.mem_union_left Q hvR⟩
  · intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rcases Finset.mem_union.mp hv with hvR | hvQ
    · have heq : K.neighborFinset v = Q := by
        ext w; simp only [SimpleGraph.mem_neighborFinset, K]
        constructor
        · rintro (⟨_, hwQ⟩ | ⟨hvQ, _⟩); exact hwQ; exact absurd hvQ (Finset.disjoint_left.mp hdisj_RQ hvR)
        · intro hwQ; exact Or.inl ⟨hvR, hwQ⟩
      rw [heq, hQcard]
    · have heq : K.neighborFinset v = R := by
        ext w; simp only [SimpleGraph.mem_neighborFinset, K]
        constructor
        · rintro (⟨hvR, _⟩ | ⟨_, hwR⟩); exact absurd hvQ (Finset.disjoint_left.mp hdisj_RQ hvR); exact hwR
        · intro hwR; exact Or.inr ⟨hvQ, hwR⟩
      rw [heq, hRcard]

/-- **Codegree Cleaning Lemma (`[JS23]` Lemma 3.2):**
If a bipartite graph `G` on `(A, B)` has NO `k`-regular subgraph (`k ≥ 1`) and `∀ u ∈ A, G.degree u ≤ m`,
then `G` has a spanning subgraph `G' ≤ G` with `(2 * k + 1) * G'.edgeFinset.card ≥ G.edgeFinset.card`
such that for all distinct `u, u' ∈ A`,
`((G'.neighborFinset u ∩ G'.neighborFinset u').card : ℝ)^k ≤ (2 * k^2)^k * m^(k - 1)`. -/
lemma clean_large_codegrees {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hbip : IsBipartiteOn G A B) (k m : ℕ) (hk : 1 ≤ k)
    (hno_kreg : ¬ HasKRegularSubgraph G k)
    (hdegA : ∀ u ∈ A, G.degree u ≤ m) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      G' ≤ G ∧ IsBipartiteOn G' A B ∧
      G.edgeFinset.card ≤ (2 * k + 1) * G'.edgeFinset.card ∧
      ∀ u ∈ A, ∀ u' ∈ A, u ≠ u' →
        ((G'.neighborFinset u ∩ G'.neighborFinset u').card : ℝ) ^ k ≤
          (2 * (k : ℝ) ^ 2) ^ k * (m : ℝ) ^ (k - 1) := by
  classical
  -- Induct on a list `L : List V` of unprocessed vertices of `A` (starting from `A.toList`)!
  -- Invariant: `A_done ⊆ A`, `G_cur ≤ G`, every pair with at least one vertex in `A_done` has small codegree,
  -- and `G.edgeFinset.card - G_cur.edgeFinset.card ≤ 2 * k * ∑ u ∈ A_done, G_cur.degree u`!
  have hstep : ∀ (L : List V) (G₀ : SimpleGraph V) [DecidableRel G₀.Adj],
      L.Nodup → (∀ u ∈ L, u ∈ A) →
      IsBipartiteOn G₀ A B → ¬ HasKRegularSubgraph G₀ k → (∀ u ∈ A, G₀.degree u ≤ m) →
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
        G' ≤ G₀ ∧
        G₀.edgeFinset.card - G'.edgeFinset.card ≤ 2 * k * (∑ u ∈ L.toFinset, G'.degree u) ∧
        (∀ x y, G₀.Adj x y → ¬ G'.Adj x y → x ∈ L.toFinset ∨ y ∈ L.toFinset) ∧
        ∀ u ∈ L.toFinset, ∀ u' ∈ L.toFinset, u ≠ u' →
          ((G'.neighborFinset u ∩ G'.neighborFinset u').card : ℝ) ^ k ≤
            (2 * (k : ℝ) ^ 2) ^ k * (m : ℝ) ^ (k - 1) := by
    intro L
    induction L with
    | nil =>
      intro G₀ _ _ _ _ _ _
      exact ⟨G₀, inferInstance, le_rfl, by simp, fun _ _ h1 h2 => (h2 h1).elim, fun u hu => by simp at hu⟩
    | cons u₀ rest ih =>
      intro G₀ _ hnodup hmem hbip₀ hno_kreg₀ hdegA₀
      rw [List.nodup_cons] at hnodup
      have hu0A : u₀ ∈ A := hmem u₀ List.mem_cons_self
      -- Process `u₀` FIRST (on `G₀`), then induct on `rest` (on `G₁`)!
      let T : Finset V := G₀.neighborFinset u₀
      let S : Finset V := rest.toFinset.filter (fun u =>
        (2 * (k : ℝ) ^ 2) ^ k * (m : ℝ) ^ (k - 1) < ((G₀.neighborFinset u₀ ∩ G₀.neighborFinset u).card : ℝ) ^ k)
      have hT_subB : T ⊆ B := fun v hv => by
        rcases hbip₀.2 u₀ v ((SimpleGraph.mem_neighborFinset _ _ _).mp hv) with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h (Finset.disjoint_left.mp hbip₀.1 hu0A)
      have hS_subA : S ⊆ A := fun u hu => hmem u (List.mem_cons_of_mem u₀ (List.mem_toFinset.mp (Finset.mem_filter.mp hu).1))
      let H : SimpleGraph V :=
        { Adj := fun x y => G₀.Adj x y ∧ ((x ∈ S ∧ y ∈ T) ∨ (x ∈ T ∧ y ∈ S))
          symm := ⟨fun _ _ h => ⟨G₀.symm.symm _ _ h.1, h.2.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
          loopless := ⟨fun x h => G₀.loopless.irrefl x h.1⟩ }
      have hH_le : H ≤ G₀ := fun _ _ h => h.1
      have hH_bip : IsBipartiteOn H S T :=
        ⟨hbip₀.1.mono hS_subA hT_subB, fun _ _ h => h.2⟩
      have hH_degS : ∀ u ∈ S, (2 * (k : ℝ) ^ 2) ^ k * (T.card : ℝ) ^ (k - 1) ≤ (H.degree u : ℝ) ^ k := by
        intro u hu
        have hgt := (Finset.mem_filter.mp hu).2
        have hN_eq : H.neighborFinset u = G₀.neighborFinset u₀ ∩ G₀.neighborFinset u := by
          ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_inter, H, T]
          constructor
          · rintro ⟨hadj, ⟨_, hvT⟩ | ⟨huT, _⟩⟩
            · exact ⟨hvT, hadj⟩
            · exact absurd (hT_subB ((SimpleGraph.mem_neighborFinset _ _ _).mpr huT)) (Finset.disjoint_left.mp hbip₀.1 (hS_subA hu))
          · rintro ⟨h1, h2⟩; exact ⟨h2, Or.inl ⟨hu, h1⟩⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hN_eq]
        have hT_le_m : (T.card : ℝ) ≤ (m : ℝ) := by
          have : T.card = G₀.degree u₀ := SimpleGraph.card_neighborFinset_eq_degree G₀ u₀
          rw [this]; exact_mod_cast hdegA₀ u₀ hu0A
        have hpow_le : (T.card : ℝ) ^ (k - 1) ≤ (m : ℝ) ^ (k - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hT_le_m (k - 1)
        have hmul := mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ (2 * (k : ℝ) ^ 2) ^ k by positivity)
        linarith
      have hH_edges : H.edgeFinset.card ≤ 2 * k * G₀.degree u₀ := by
        have h1 := large_degrees_force_Kkk H S T hH_bip k hk (fun h => hno_kreg₀ (h.mono hH_le)) hH_degS
        rwa [SimpleGraph.card_neighborFinset_eq_degree] at h1
      -- Delete `H`'s edges from `G₀` to form `G₁`: note `u₀ ∉ S`, so `u₀`'s edges are UNTOUCHED!
      let G₁ : SimpleGraph V := G₀ \ H
      have hG1_le : G₁ ≤ G₀ := fun _ _ h => h.1
      have hG1_bip : IsBipartiteOn G₁ A B := ⟨hbip₀.1, fun x y h => hbip₀.2 x y (hG1_le h)⟩
      have hG1_degA : ∀ u ∈ A, G₁.degree u ≤ m := fun u hu =>
        (SimpleGraph.degree_le_of_le hG1_le).trans (hdegA₀ u hu)
      have hu0_notS : u₀ ∉ S := fun h => hnodup.1 (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
      have hu0_notT : u₀ ∉ T := fun h => G₀.loopless.irrefl u₀ ((SimpleGraph.mem_neighborFinset _ _ _).mp h)
      have hu0_nbrs : G₁.neighborFinset u₀ = G₀.neighborFinset u₀ := by
        ext v; simp only [SimpleGraph.mem_neighborFinset, G₁, SimpleGraph.sdiff_adj, H]
        constructor
        · exact fun h => h.1
        · intro hadj; refine ⟨hadj, fun h => ?_⟩
          rcases h.2 with ⟨h1, _⟩ | ⟨h1, _⟩; exact hu0_notS h1; exact hu0_notT h1
      have hG0_G1_card : G₀.edgeFinset.card - G₁.edgeFinset.card ≤ H.edgeFinset.card := by
        have hsub : G₀.edgeFinset \ G₁.edgeFinset ⊆ H.edgeFinset := by
          intro e he
          rcases Finset.mem_sdiff.mp he with ⟨h0, h1⟩
          rw [SimpleGraph.mem_edgeFinset] at h0 h1 ⊢
          induction e using Sym2.ind with
          | _ x y =>
            by_contra hnH
            exact h1 ⟨h0, hnH⟩
        have hle1 : G₁.edgeFinset ⊆ G₀.edgeFinset := SimpleGraph.edgeFinset_mono hG1_le
        have hcard_sdiff : (G₀.edgeFinset \ G₁.edgeFinset).card = G₀.edgeFinset.card - G₁.edgeFinset.card := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hle1]
        have hle2 := Finset.card_le_card hsub
        omega
      -- Moreover, for every `u ∈ rest`, `codeg_{G₁}(u₀, u) ≤ bound`!
      have hu0_codeg : ∀ u ∈ rest.toFinset,
          ((G₁.neighborFinset u₀ ∩ G₁.neighborFinset u).card : ℝ) ^ k ≤
            (2 * (k : ℝ) ^ 2) ^ k * (m : ℝ) ^ (k - 1) := by
        intro u hu
        by_cases huS : u ∈ S
        · have hemp : G₁.neighborFinset u₀ ∩ G₁.neighborFinset u = ∅ := by
            ext v; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, hu0_nbrs]
            rintro ⟨hvT, hvu⟩
            rw [SimpleGraph.mem_neighborFinset] at hvu
            exact hvu.2 ⟨hvu.1, Or.inl ⟨huS, hvT⟩⟩
          rw [hemp, Finset.card_empty, Nat.cast_zero, zero_pow (by omega : k ≠ 0)]; positivity
        · have hle : ¬ ((2 * (k : ℝ) ^ 2) ^ k * (m : ℝ) ^ (k - 1) < ((G₀.neighborFinset u₀ ∩ G₀.neighborFinset u).card : ℝ) ^ k) :=
            fun h => huS (Finset.mem_filter.mpr ⟨hu, h⟩)
          push Not at hle
          have hsub : G₁.neighborFinset u₀ ∩ G₁.neighborFinset u ⊆ G₀.neighborFinset u₀ ∩ G₀.neighborFinset u := by
            intro v hv; rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hG1_le ((SimpleGraph.mem_neighborFinset _ _ _).mp h1)),
              (SimpleGraph.mem_neighborFinset _ _ _).mpr (hG1_le ((SimpleGraph.mem_neighborFinset _ _ _).mp h2))⟩
          have hcard : ((G₁.neighborFinset u₀ ∩ G₁.neighborFinset u).card : ℝ) ≤
              ((G₀.neighborFinset u₀ ∩ G₀.neighborFinset u).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard k).trans hle
      -- Now apply `ih` to `G₁`!
      obtain ⟨G', _, hG'_le, hG'_card, hG'_del, hG'_codeg⟩ :=
        ih G₁ hnodup.2 (fun u hu => hmem u (List.mem_cons_of_mem u₀ hu))
          hG1_bip (fun h => hno_kreg₀ (h.mono hG1_le)) hG1_degA
      -- Since `u₀ ∉ rest.toFinset` and `u₀ ∈ A`, NO edge incident to `u₀` was deleted in `G₁ \ G'`!
      have hu0_deg_eq : G'.degree u₀ = G₀.degree u₀ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, ← hu0_nbrs]
        congr 1; ext v; simp only [SimpleGraph.mem_neighborFinset]
        constructor
        · exact fun h => hG'_le h
        · intro h1
          by_contra hn
          rcases hG'_del u₀ v h1 hn with hu0_r | hv_r
          · exact hnodup.1 (List.mem_toFinset.mp hu0_r)
          · have hvA : v ∈ A := hmem v (List.mem_cons_of_mem u₀ (List.mem_toFinset.mp hv_r))
            rcases hG1_bip.2 u₀ v h1 with ⟨_, hvB⟩ | ⟨hu0B, _⟩
            · exact Finset.disjoint_left.mp hG1_bip.1 hvA hvB
            · exact Finset.disjoint_left.mp hG1_bip.1 hu0A hu0B
      refine ⟨G', inferInstance, hG'_le.trans hG1_le, ?_, ?_, ?_⟩
      · -- Edge-deletion bound:
        have hle_G1 : G₁.edgeFinset.card ≤ G₀.edgeFinset.card := Finset.card_le_card (SimpleGraph.edgeFinset_mono hG1_le)
        have hle_G' : G'.edgeFinset.card ≤ G₁.edgeFinset.card := Finset.card_le_card (SimpleGraph.edgeFinset_mono hG'_le)
        have hsum_cons : ∑ u ∈ (u₀ :: rest).toFinset, G'.degree u =
            G'.degree u₀ + ∑ u ∈ rest.toFinset, G'.degree u := by
          rw [List.toFinset_cons, Finset.sum_insert (by simp [hnodup.1])]
        rw [hsum_cons, hu0_deg_eq, mul_add]
        have htri : G₀.edgeFinset.card - G'.edgeFinset.card ≤
            (G₀.edgeFinset.card - G₁.edgeFinset.card) + (G₁.edgeFinset.card - G'.edgeFinset.card) := by omega
        have hG'_card' : G₁.edgeFinset.card - G'.edgeFinset.card ≤ 2 * k * ∑ u ∈ rest.toFinset, G'.degree u := by
          convert hG'_card
        calc G₀.edgeFinset.card - G'.edgeFinset.card
            ≤ (G₀.edgeFinset.card - G₁.edgeFinset.card) + (G₁.edgeFinset.card - G'.edgeFinset.card) := htri
          _ ≤ H.edgeFinset.card + 2 * k * ∑ u ∈ rest.toFinset, G'.degree u := Nat.add_le_add hG0_G1_card hG'_card' 
          _ ≤ 2 * k * G₀.degree u₀ + 2 * k * ∑ u ∈ rest.toFinset, G'.degree u := Nat.add_le_add_right hH_edges _
      · -- Every deleted edge has an endpoint in `(u₀ :: rest).toFinset`:
        intro x y h0 hn'
        by_cases h1 : G₁.Adj x y
        · rcases hG'_del x y h1 hn' with hx | hy
          · exact Or.inl (by simp [List.mem_toFinset.mp hx])
          · exact Or.inr (by simp [List.mem_toFinset.mp hy])
        · have hHxy : H.Adj x y := by by_contra hnH; exact h1 ⟨h0, hnH⟩
          rcases hHxy.2 with ⟨hxS, _⟩ | ⟨_, hyS⟩
          · exact Or.inl (by simp [List.mem_toFinset.mp (Finset.mem_filter.mp hxS).1])
          · exact Or.inr (by simp [List.mem_toFinset.mp (Finset.mem_filter.mp hyS).1])
      · -- Codegree bound on `(u₀ :: rest).toFinset`:
        intro u hu u' hu' hne
        rw [List.toFinset_cons, Finset.mem_insert] at hu hu'
        have hmono : ∀ a b, ((G'.neighborFinset a ∩ G'.neighborFinset b).card : ℝ) ^ k ≤
            ((G₁.neighborFinset a ∩ G₁.neighborFinset b).card : ℝ) ^ k := by
          intro a b
          refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ k
          exact_mod_cast Finset.card_le_card (fun v hv => by
            rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hG'_le ((SimpleGraph.mem_neighborFinset _ _ _).mp h1)),
              (SimpleGraph.mem_neighborFinset _ _ _).mpr (hG'_le ((SimpleGraph.mem_neighborFinset _ _ _).mp h2))⟩)
        rcases hu with hu0 | hu_r <;> rcases hu' with hu0' | hu'_r
        · exact (hne (hu0.trans hu0'.symm)).elim
        · rw [hu0]; exact (hmono u₀ u').trans (hu0_codeg u' hu'_r)
        · rw [hu0', Finset.inter_comm]
          exact (hmono u₀ u).trans (hu0_codeg u hu_r)
        · exact hG'_codeg u hu_r u' hu'_r hne
  obtain ⟨G', _, hG'_le, hG'_card, _, hG'_codeg⟩ :=
    hstep A.toList G (Finset.nodup_toList A) (fun u hu => (Finset.mem_toList).mp hu) hbip hno_kreg hdegA
  have hG'_bip : IsBipartiteOn G' A B := ⟨hbip.1, fun x y h => hbip.2 x y (hG'_le h)⟩
  have hsum_A : ∑ u ∈ A, G'.degree u = G'.edgeFinset.card := bipartite_sum_degrees_left G' hG'_bip
  rw [Finset.toList_toFinset] at hG'_card hG'_codeg
  rw [hsum_A] at hG'_card
  refine ⟨G', inferInstance, hG'_le, hG'_bip, ?_, hG'_codeg⟩
  have hle_G' : G'.edgeFinset.card ≤ G.edgeFinset.card := Finset.card_le_card (SimpleGraph.edgeFinset_mono hG'_le)
  have heq : (2 * k + 1) * G'.edgeFinset.card = 2 * k * G'.edgeFinset.card + G'.edgeFinset.card := by ring
  omega

/-! ## Section 2: Almost-Biregular Graphs & Iterated `L`-Reduction (`[JS23]` Lemmas 3.5–3.6) -/

/-- Trim a bipartite graph on `(A, B)` where every `v ∈ B` has degree `≥ d` into `A`
to a subgraph `G' ≤ G` on `(A, B)` where every `v ∈ B` has degree EXACTLY `d`. -/
lemma bipartite_trim_right_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (hdisj : Disjoint A B)
    (d : ℕ) (hdegB : ∀ v ∈ B, d ≤ (G.neighborFinset v ∩ A).card) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      G' ≤ G ∧ IsBipartiteOn G' A B ∧ ∀ v ∈ B, G'.degree v = d := by
  classical
  have hex : ∀ v : V, ∃ S : Finset V, v ∈ B → S ⊆ G.neighborFinset v ∩ A ∧ S.card = d := by
    intro v
    by_cases hv : v ∈ B
    · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (hdegB v hv)
      exact ⟨S, fun _ => ⟨hSsub, hScard⟩⟩
    · exact ⟨∅, fun h => (hv h).elim⟩
  choose f hf using hex
  let G' : SimpleGraph V :=
    { Adj := fun x y => (x ∈ B ∧ y ∈ f x) ∨ (y ∈ B ∧ x ∈ f y)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => by
        rcases h with ⟨hxB, hxf⟩ | ⟨hxB, hxf⟩
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp ((hf x hxB).1 hxf)).2 hxB
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp ((hf x hxB).1 hxf)).2 hxB⟩ }
  refine ⟨G', inferInstance, ?_, ⟨hdisj, ?_⟩, ?_⟩
  · intro x y h
    rcases h with ⟨hxB, hyf⟩ | ⟨hyB, hxf⟩
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp ((hf x hxB).1 hyf)).1
    · exact G.symm.symm _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp ((hf y hyB).1 hxf)).1)
  · intro x y h
    rcases h with ⟨hxB, hyf⟩ | ⟨hyB, hxf⟩
    · exact Or.inr ⟨hxB, (Finset.mem_inter.mp ((hf x hxB).1 hyf)).2⟩
    · exact Or.inl ⟨(Finset.mem_inter.mp ((hf y hyB).1 hxf)).2, hyB⟩
  · intro v hvB
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : G'.neighborFinset v = f v := by
      ext u; simp only [SimpleGraph.mem_neighborFinset, G']
      constructor
      · rintro (⟨_, huf⟩ | ⟨huB, hvf⟩)
        · exact huf
        · exact absurd (Finset.mem_inter.mp ((hf u huB).1 hvf)).2 (Finset.disjoint_right.mp hdisj hvB)
      · intro huf; exact Or.inl ⟨hvB, huf⟩
    rw [heq]; exact (hf v hvB).2

/-- Wrapper around `regular_subgraph_in_almost_regular` for a graph supported on a nonempty `W : Finset V`. -/
lemma regular_subgraph_in_almost_regular_on {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (hWne : W.Nonempty)
    (hsupp : ∀ u v, G.Adj u v → u ∈ W ∧ v ∈ W)
    (lam d : ℝ) (hlam : 1 ≤ lam)
    (havg : d * (W.card : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ))
    (hΔ : ∀ v ∈ W, (G.degree v : ℝ) ≤ lam * d)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : (10 ^ 11 : ℝ) * (4 * lam) ^ 3 * (r : ℝ) ≤ d) :
    HasKRegularSubgraph G r := by
  classical
  let GW : SimpleGraph W :=
    { Adj := fun u v => G.Adj u.1 v.1
      symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
      loopless := ⟨fun u h => G.loopless.irrefl u.1 h⟩ }
  have hGW_deg : ∀ u : W, GW.degree u = G.degree u.1 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v _ => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro v hv; exact (SimpleGraph.mem_neighborFinset G u.1 v.1).mpr ((SimpleGraph.mem_neighborFinset GW u v).mp hv)
    · intro w hw
      have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      exact ⟨⟨w, (hsupp u.1 w hadj).2⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
  have hGW_edges : GW.edgeFinset.card = G.edgeFinset.card := by
    have h1 := GW.sum_degrees_eq_twice_card_edges
    have h2 := G.sum_degrees_eq_twice_card_edges
    have hsum1 : ∑ u : W, GW.degree u = ∑ v ∈ W, G.degree v := by
      rw [← Finset.sum_attach W (fun v => G.degree v)]
      exact Finset.sum_congr rfl (fun u _ => hGW_deg u)
    have hsum2 : ∑ v : V, G.degree v = ∑ v ∈ W, G.degree v := by
      symm; refine Finset.sum_subset (Finset.subset_univ W) (fun v _ hvW => ?_)
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
      exact fun hadj => hvW (hsupp v w hadj).1
    omega
  have hW_pos : 0 < Fintype.card W := by rw [Fintype.card_coe]; exact Finset.card_pos.mpr hWne
  have hGW_avg : d * (Fintype.card W : ℝ) ≤ 2 * (GW.edgeFinset.card : ℝ) := by
    rw [Fintype.card_coe, hGW_edges]; exact havg
  obtain ⟨SW, K, _, hSWne, hK_le, hK_supp, hK_deg⟩ :=
    regular_subgraph_in_almost_regular GW hW_pos lam d hlam hGW_avg
      (fun u => by rw [hGW_deg u]; exact hΔ u.1 u.2) r hr1 hr
  let S : Finset V := SW.image Subtype.val
  let K_V : SimpleGraph V :=
    { Adj := fun u v => ∃ hu : u ∈ W, ∃ hv : v ∈ W, K.Adj ⟨u, hu⟩ ⟨v, hv⟩
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, K.symm.symm _ _ h⟩⟩
      loopless := ⟨fun u ⟨hu, _, h⟩ => K.loopless.irrefl ⟨u, hu⟩ h⟩ }
  refine ⟨S, K_V, inferInstance, hSWne.image _, fun _ _ ⟨_, _, h⟩ => hK_le h, ?_, ?_⟩
  · intro u v ⟨hu, hv, hadj⟩
    have ⟨h1, h2⟩ := hK_supp ⟨u, hu⟩ ⟨v, hv⟩ hadj
    exact ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩
  · intro v hvS
    rcases Finset.mem_image.mp hvS with ⟨u, huSW, rfl⟩
    rw [← hK_deg u huSW, ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw => ⟨w, ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).2.choose⟩) ?_ ?_ ?_
    · intro w hw; rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hw with ⟨_, _, hadj⟩
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
    · intro _ _ _ _ heq; exact congrArg Subtype.val heq
    · intro w hw
      exact ⟨w.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨u.2, w.2, (SimpleGraph.mem_neighborFinset _ _ _).mp hw⟩, Subtype.ext rfl⟩

/-- `(L, δ)`-almost-biregular bipartite graph (`[JS23]` Definition 3.4). -/
def IsAlmostBiregular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (L : ℝ) (δ : ℕ) : Prop :=
  IsBipartiteOn G A B ∧ A.Nonempty ∧ B.Nonempty ∧ A.card ≤ B.card ∧
  (∀ v ∈ B, G.degree v = δ) ∧
  (∀ u ∈ A, (G.degree u : ℝ) ≤ L * ((δ : ℝ) * (B.card : ℝ) / (A.card : ℝ)))

lemma IsAlmostBiregular.mono_L {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Finset V} {L₁ L₂ : ℝ} {δ : ℕ}
    (h : IsAlmostBiregular G A B L₁ δ) (hL : L₁ ≤ L₂) :
    IsAlmostBiregular G A B L₂ δ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun u hu =>
    (h.2.2.2.2.2 u hu).trans (mul_le_mul_of_nonneg_right hL (by positivity))⟩

/-- **Finding a Nearly-Regular Subgraph (`[JS23]` Lemma 3.6):**
Every `(L, δ)`-almost-biregular graph (`1 ≤ L`, `1 ≤ δ`) contains a subgraph `G' ≤ G`
supported on a nonempty `W ⊆ A ∪ B` with average degree `≥ δ / 2` and max degree `≤ 4 * L * δ`. -/
lemma find_nearly_reg_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (L : ℝ) (δ : ℕ)
    (hL : 1 ≤ L) (hδ : 1 ≤ δ) (hbr : IsAlmostBiregular G A B L δ) :
    ∃ (W : Finset V) (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
      W.Nonempty ∧ G' ≤ G ∧ (∀ u v, G'.Adj u v → u ∈ W ∧ v ∈ W) ∧
      ((δ : ℝ) / 2) * (W.card : ℝ) ≤ 2 * (G'.edgeFinset.card : ℝ) ∧
      ∀ v ∈ W, (G'.degree v : ℝ) ≤ 4 * L * (δ : ℝ) := by
  classical
  rcases hbr with ⟨hbip, hAne, hBne, hAB, hdegB, hdegA⟩
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
  have hδpos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hLpos : (0 : ℝ) < L := by linarith
  have hAB_r : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hAB
  -- Edge count `e(G) = δ * |B|`:
  have hE_eq : (G.edgeFinset.card : ℝ) = (δ : ℝ) * (B.card : ℝ) := by
    have h1 := bipartite_sum_degrees_right G hbip
    have h2 : ∑ v ∈ B, G.degree v = B.card * δ := by
      rw [Finset.sum_congr rfl (fun v hv => hdegB v hv), Finset.sum_const, smul_eq_mul]
    rw [h2] at h1; exact_mod_cast (by linarith : G.edgeFinset.card = δ * B.card)
  -- Bernoulli sampling on `B` with probability `q = |A| / |B| ∈ (0, 1]`:
  let q : ℝ := (A.card : ℝ) / (B.card : ℝ)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by dsimp [q]; rw [div_le_one hBpos]; exact hAB_r
  let p : V → ℝ := fun v => if v ∈ B then q else 0
  have hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1 := fun v => by dsimp [p]; split_ifs <;> constructor <;> linarith
  -- For any `S : Finset V`, define `B' := S ∩ B`, `X(S) = ∑ u ∈ A, |N(u) ∩ B'|`,
  -- `Y(S) = ∑ u ∈ A, if 4 L δ ≤ |N(u) ∩ B'| then |N(u) ∩ B'| else 0`.
  let X (S : Finset V) : ℝ := ∑ u ∈ A, ((S ∩ G.neighborFinset u).card : ℝ)
  let Y (S : Finset V) : ℝ :=
    ∑ u ∈ A, if 4 * L * (δ : ℝ) ≤ ((S ∩ G.neighborFinset u).card : ℝ)
             then ((S ∩ G.neighborFinset u).card : ℝ) else 0
  have hNu_subB : ∀ u ∈ A, G.neighborFinset u ⊆ B := fun u hu v hv => by
    rcases hbip.2 u v ((SimpleGraph.mem_neighborFinset _ _ _).mp hv) with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (Finset.disjoint_left.mp hbip.1 hu)
  -- `E[X] = ∑ u ∈ A, d(u) * q = e(G) * q = δ * |A|`:
  have hEX : ∑ S : Finset V, bernWt p S * X S = (δ : ℝ) * (A.card : ℝ) := by
    simp_rw [X, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ u ∈ A, ∑ S : Finset V, bernWt p S * ((S ∩ G.neighborFinset u).card : ℝ) =
        (G.degree u : ℝ) * q := by
      intro u hu
      rw [sum_bernWt_card_inter p (G.neighborFinset u)]
      have hsq : ∑ v ∈ G.neighborFinset u, p v = ∑ _v ∈ G.neighborFinset u, q :=
        Finset.sum_congr rfl (fun v hv => by dsimp [p]; simp only [hNu_subB u hu hv, ↓reduceIte])
      rw [hsq, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsumA : (∑ u ∈ A, (G.degree u : ℝ)) = (G.edgeFinset.card : ℝ) := by
      exact_mod_cast bipartite_sum_degrees_left G hbip
    rw [hsumA, hE_eq]; dsimp [q]; field_simp
  -- `E[Y] ≤ δ * |A| / 2`!
  have hEY : ∑ S : Finset V, bernWt p S * Y S ≤ (δ : ℝ) * (A.card : ℝ) / 2 := by
    simp_rw [Y, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ u ∈ A,
        ∑ S : Finset V, bernWt p S *
          (if 4 * L * (δ : ℝ) ≤ ((S ∩ G.neighborFinset u).card : ℝ)
           then ((S ∩ G.neighborFinset u).card : ℝ) else 0) ≤
          (G.degree u : ℝ) * q / 2 := by
      intro u hu
      -- Rewrite each summand as `∑ v ∈ N(u), if v ∈ S ∧ 4 L δ ≤ |S ∩ N(u)| then 1 else 0`!
      have hrew : ∀ S : Finset V,
          (if 4 * L * (δ : ℝ) ≤ ((S ∩ G.neighborFinset u).card : ℝ)
           then ((S ∩ G.neighborFinset u).card : ℝ) else 0) =
          ∑ v ∈ G.neighborFinset u,
            if v ∈ S ∧ 4 * L * (δ : ℝ) ≤ ((S ∩ G.neighborFinset u).card : ℝ) then (1 : ℝ) else 0 := by
        intro S
        split_ifs with hge
        · simp only [hge, and_true, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext v; simp [and_comm]
        · simp only [hge, and_false, ite_false, Finset.sum_const_zero]
      simp_rw [hrew, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hper_v : ∀ v ∈ G.neighborFinset u,
          ∑ S : Finset V, bernWt p S *
            (if v ∈ S ∧ 4 * L * (δ : ℝ) ≤ ((S ∩ G.neighborFinset u).card : ℝ) then (1 : ℝ) else 0) ≤
            q / 2 := by
        intro v hv
        have hvB : v ∈ B := hNu_subB u hu hv
        -- Markov bound: `1_{v ∈ S ∧ 4 L δ ≤ |S ∩ N(u)|} ≤ (1 / (4 L δ)) * 1_{v ∈ S} * |S ∩ N(u)|`!
        have hmark :
            ∑ S : Finset V, bernWt p S *
              (if v ∈ S ∧ 4 * L * (δ : ℝ) ≤ ((S ∩ G.neighborFinset u).card : ℝ) then (1 : ℝ) else 0) ≤
            (4 * L * (δ : ℝ))⁻¹ *
              ∑ S : Finset V, bernWt p S * (if v ∈ S then ((S ∩ G.neighborFinset u).card : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun S _ => ?_)
          have hwt := bernWt_nonneg hp S
          by_cases hvS : v ∈ S
          · by_cases hge : 4 * L * (δ : ℝ) ≤ ((S ∩ G.neighborFinset u).card : ℝ)
            · simp only [hvS, hge, and_self, ite_true, mul_one]
              have h1 : 1 ≤ (4 * L * (δ : ℝ))⁻¹ * ((S ∩ G.neighborFinset u).card : ℝ) := by
                rw [inv_mul_eq_div, one_le_div (by positivity)]; exact hge
              nlinarith
            · simp only [hvS, hge, and_false, ite_false, ite_true, mul_zero]
              exact mul_nonneg (inv_nonneg.mpr (by positivity)) (mul_nonneg hwt (Nat.cast_nonneg _))
          · simp [hvS]
        -- Compute `∑ S, bernWt p S * (if v ∈ S then |S ∩ N(u)| else 0) = q + (d(u) - 1) * q^2`!
        have hexp_v :
            ∑ S : Finset V, bernWt p S * (if v ∈ S then ((S ∩ G.neighborFinset u).card : ℝ) else 0) =
            q + ((G.degree u : ℝ) - 1) * q ^ 2 := by
          have hsplit : ∀ S : Finset V,
              (if v ∈ S then ((S ∩ G.neighborFinset u).card : ℝ) else 0) =
              ∑ w ∈ G.neighborFinset u, if ({v, w} : Finset V) ⊆ S then (1 : ℝ) else 0 := by
            intro S
            by_cases hvS : v ∈ S
            · simp only [hvS, ↓reduceIte]
              have hcard : ((S ∩ G.neighborFinset u).card : ℝ) =
                  ∑ w ∈ G.neighborFinset u, if w ∈ S then (1 : ℝ) else 0 := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                congr 2; ext w; simp [and_comm]
              rw [hcard]
              refine Finset.sum_congr rfl (fun w _ => ?_)
              simp [Finset.insert_subset_iff, hvS]
            · simp only [hvS, ↓reduceIte]
              symm; refine Finset.sum_eq_zero (fun w _ => ?_)
              split_ifs with hsub
              · exact absurd (hsub (by simp)) hvS
              · rfl
          simp_rw [hsplit, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hpair : ∀ w ∈ G.neighborFinset u,
              ∑ S : Finset V, bernWt p S * (if ({v, w} : Finset V) ⊆ S then (1 : ℝ) else 0) =
              if w = v then q else q ^ 2 := by
            intro w hw
            have h1 := sum_bernWt_subset p ({v, w} : Finset V)
            have h2 : ∑ S : Finset V, bernWt p S * (if ({v, w} : Finset V) ⊆ S then (1 : ℝ) else 0) =
                ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => ({v, w} : Finset V) ⊆ S), bernWt p S := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
            rw [h2, h1]
            by_cases hwv : w = v
            · subst hwv; simp only [↓reduceIte, Finset.pair_eq_singleton, Finset.prod_singleton]; dsimp [p]; simp only [hvB, ↓reduceIte]
            · simp only [hwv, ↓reduceIte, Finset.prod_pair (Ne.symm hwv)]; dsimp [p]
              simp only [hvB, hNu_subB u hu hw, ↓reduceIte]; rw [sq]
          rw [Finset.sum_congr rfl hpair, ← Finset.add_sum_erase _ _ hv]; simp only [↓reduceIte]
          have hcard_er : ((G.neighborFinset u).erase v).card = G.degree u - 1 := by
            rw [Finset.card_erase_of_mem hv, SimpleGraph.card_neighborFinset_eq_degree]
          have h1_le : 1 ≤ G.degree u := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, hv⟩
          have hsum_er : ∑ w ∈ (G.neighborFinset u).erase v, (if w = v then q else q ^ 2) =
              ((G.degree u : ℝ) - 1) * q ^ 2 := by
            have hsq : (∑ w ∈ (G.neighborFinset u).erase v, if w = v then q else q ^ 2) = ∑ _w ∈ (G.neighborFinset u).erase v, q ^ 2 :=
              Finset.sum_congr rfl (fun w hw => by simp only [Finset.ne_of_mem_erase hw, ↓reduceIte])
            rw [hsq, Finset.sum_const, nsmul_eq_mul, hcard_er, Nat.cast_sub h1_le, Nat.cast_one]
          rw [hsum_er]
        -- Bound `q + (d(u) - 1) * q^2 ≤ 2 * L * δ * q`:
        have hdu_q : (G.degree u : ℝ) * q ≤ L * (δ : ℝ) := by
          have hdu := hdegA u hu
          have hmul : L * ((δ : ℝ) * (B.card : ℝ) / (A.card : ℝ)) * q = L * (δ : ℝ) := by
            dsimp [q]; field_simp
          nlinarith [mul_le_mul_of_nonneg_right hdu hq0]
        have hnum_le : q + ((G.degree u : ℝ) - 1) * q ^ 2 ≤ 2 * L * (δ : ℝ) * q := by
          have hδ1 : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
          have h1 : 1 ≤ L * (δ : ℝ) := by nlinarith
          have h2 : ((G.degree u : ℝ) - 1) * q ^ 2 ≤ (G.degree u : ℝ) * q * q := by nlinarith [sq_nonneg q]
          have h3 : (G.degree u : ℝ) * q * q ≤ L * (δ : ℝ) * q := mul_le_mul_of_nonneg_right hdu_q hq0
          nlinarith
        have hdiv : (4 * L * (δ : ℝ))⁻¹ * (q + ((G.degree u : ℝ) - 1) * q ^ 2) ≤ q / 2 := by
          rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
          linarith
        rw [hexp_v] at hmark; linarith
      calc _ ≤ ∑ _v ∈ G.neighborFinset u, (q / 2) := Finset.sum_le_sum hper_v
        _ = (G.degree u : ℝ) * q / 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]; ring
    calc _ ≤ ∑ u ∈ A, (G.degree u : ℝ) * q / 2 := Finset.sum_le_sum hterm
      _ = (∑ u ∈ A, (G.degree u : ℝ)) * q / 2 := by
          have h1 : ∑ u ∈ A, (G.degree u : ℝ) * q / 2 = ∑ u ∈ A, (G.degree u : ℝ) * (q / 2) := Finset.sum_congr rfl (fun _ _ => by ring)
          rw [h1, ← Finset.sum_mul]; ring
      _ = (δ : ℝ) * (A.card : ℝ) / 2 := by
          have hsumA : (∑ u ∈ A, (G.degree u : ℝ)) = (G.edgeFinset.card : ℝ) := by
            exact_mod_cast bipartite_sum_degrees_left G hbip
          rw [hsumA, hE_eq]; dsimp [q]; field_simp
  -- `E[(|A| + |S ∩ B|) * δ / 4] = δ * |A| / 2`:
  have hEB : ∑ S : Finset V, bernWt p S * (((A.card : ℝ) + ((S ∩ B).card : ℝ)) * (δ : ℝ) / 4) =
      (δ : ℝ) * (A.card : ℝ) / 2 := by
    have hsplit : ∀ S : Finset V,
        bernWt p S * (((A.card : ℝ) + ((S ∩ B).card : ℝ)) * (δ : ℝ) / 4) =
        ((A.card : ℝ) * (δ : ℝ) / 4) * bernWt p S + ((δ : ℝ) / 4) * (bernWt p S * ((S ∩ B).card : ℝ)) := by
      intro S; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, sum_bernWt_eq_one, sum_bernWt_card_inter]
    have hsumB : ∑ v ∈ B, p v = (A.card : ℝ) := by
      have hsq : ∑ v ∈ B, p v = ∑ _v ∈ B, q := Finset.sum_congr rfl (fun v hv => by dsimp [p]; simp only [hv, ↓reduceIte])
      rw [hsq, Finset.sum_const, nsmul_eq_mul]
      dsimp [q]; field_simp
    rw [hsumB]; ring
  -- Combine: `E[X - Y - (|A| + |S ∩ B|) * δ / 4] ≥ 0`, so ∃ `S` with `X(S) - Y(S) ≥ (|A| + |S ∩ B|) * δ / 4`!
  have hE_ge : 0 ≤ ∑ S : Finset V, bernWt p S * (X S - Y S - ((A.card : ℝ) + ((S ∩ B).card : ℝ)) * (δ : ℝ) / 4) := by
    have hrew : ∀ S : Finset V,
        bernWt p S * (X S - Y S - ((A.card : ℝ) + ((S ∩ B).card : ℝ)) * (δ : ℝ) / 4) =
        bernWt p S * X S - bernWt p S * Y S - bernWt p S * (((A.card : ℝ) + ((S ∩ B).card : ℝ)) * (δ : ℝ) / 4) := by
      intro S; ring
    simp_rw [hrew, Finset.sum_sub_distrib]
    linarith
  have hex_S : ∃ S : Finset V, 0 ≤ X S - Y S - ((A.card : ℝ) + ((S ∩ B).card : ℝ)) * (δ : ℝ) / 4 := by
    by_contra hall; push Not at hall
    have hneg : ∑ S : Finset V, bernWt p S * (X S - Y S - ((A.card : ℝ) + ((S ∩ B).card : ℝ)) * (δ : ℝ) / 4) < 0 := by
      have hpos_wt : ∃ S₀ : Finset V, 0 < bernWt p S₀ := by
        by_contra h0; push Not at h0
        have hsum0 : ∑ S : Finset V, bernWt p S ≤ 0 := Finset.sum_nonpos (fun S _ => h0 S)
        linarith [sum_bernWt_eq_one p]
      obtain ⟨S₀, hS0⟩ := hpos_wt
      have hlt_S0 : bernWt p S₀ * (X S₀ - Y S₀ - ((A.card : ℝ) + ((S₀ ∩ B).card : ℝ)) * (δ : ℝ) / 4) < 0 :=
        mul_neg_of_pos_of_neg hS0 (hall S₀)
      have hle_rest : ∑ S ∈ Finset.univ.erase S₀,
          bernWt p S * (X S - Y S - ((A.card : ℝ) + ((S ∩ B).card : ℝ)) * (δ : ℝ) / 4) ≤ 0 :=
        Finset.sum_nonpos (fun S _ => mul_nonpos_of_nonneg_of_nonpos (bernWt_nonneg hp S) (le_of_lt (hall S)))
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S₀)]; linarith
    linarith
  obtain ⟨S, hSgood⟩ := hex_S
  let B' : Finset V := S ∩ B
  let A_good : Finset V := A.filter (fun u => ((S ∩ G.neighborFinset u).card : ℝ) < 4 * L * (δ : ℝ))
  let W : Finset V := A ∪ B'
  let G' : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ ((x ∈ A_good ∧ y ∈ B') ∨ (x ∈ B' ∧ y ∈ A_good))
      symm := ⟨fun _ _ h => ⟨G.symm.symm _ _ h.1, h.2.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hG'_le : G' ≤ G := fun _ _ h => h.1
  have hG'_bip : IsBipartiteOn G' A_good B' :=
    ⟨hbip.1.mono (Finset.filter_subset _ _) Finset.inter_subset_right, fun _ _ h => h.2⟩
  have hW_card : (W.card : ℝ) = (A.card : ℝ) + (B'.card : ℝ) := by
    have hdisj : Disjoint A B' := hbip.1.mono le_rfl Finset.inter_subset_right
    exact_mod_cast Finset.card_union_of_disjoint hdisj
  have hG'_degA : ∀ u ∈ A_good, G'.degree u = (S ∩ G.neighborFinset u).card := by
    intro u hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_inter, G', B']
    constructor
    · rintro ⟨hadj, ⟨_, hvS, _⟩ | ⟨⟨_, hvB⟩, _⟩⟩
      · exact ⟨hvS, hadj⟩
      · exact absurd (Finset.filter_subset _ _ hu) (Finset.disjoint_right.mp hbip.1 hvB)
    · rintro ⟨hvS, hadj⟩
      exact ⟨hadj, Or.inl ⟨hu, hvS, hNu_subB u (Finset.filter_subset _ _ hu) ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)⟩⟩
  have hG'_edges : (G'.edgeFinset.card : ℝ) = X S - Y S := by
    have h1 := bipartite_sum_degrees_left G' hG'_bip
    have h1_r : (G'.edgeFinset.card : ℝ) = ∑ u ∈ A_good, ((S ∩ G.neighborFinset u).card : ℝ) := by
      rw [← h1]; push_cast; exact Finset.sum_congr rfl (fun u hu => by exact_mod_cast hG'_degA u hu)
    rw [h1_r]
    dsimp [X, Y, A_good]
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    split_ifs <;> linarith
  refine ⟨W, G', inferInstance, hAne.mono Finset.subset_union_left, hG'_le, ?_, ?_, ?_⟩
  · intro u v ⟨_, h⟩
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨Finset.mem_union_left _ (Finset.filter_subset _ _ hu), Finset.mem_union_right _ hv⟩
    · exact ⟨Finset.mem_union_right _ hu, Finset.mem_union_left _ (Finset.filter_subset _ _ hv)⟩
  · rw [hW_card, hG'_edges]; linarith
  · intro v hvW
    rcases Finset.mem_union.mp hvW with hvA | hvB'
    · by_cases hvG : v ∈ A_good
      · rw [hG'_degA v hvG]; exact le_of_lt (Finset.mem_filter.mp hvG).2
      · have hdeg0 : G'.degree v = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false, G', B', Finset.mem_inter]
          rintro ⟨_, ⟨h1, _⟩ | ⟨⟨_, h1⟩, _⟩⟩
          · exact hvG h1
          · exact Finset.disjoint_left.mp hbip.1 hvA h1
        rw [hdeg0]; simp; positivity
    · have h1 : (G'.degree v : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast SimpleGraph.degree_le_of_le hG'_le
      rw [hdegB v (Finset.mem_inter.mp hvB').2] at h1
      nlinarith

/-- One step-down induction reducing `(L, δ)`-almost-biregularity either to `L ≤ 4` (with `δ' ≥ d`)
or to `(192 * δ / d, d / 8)`-almost-biregularity. -/
lemma almost_bireg_step_down {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (L : ℝ) (δ d : ℕ),
      IsAlmostBiregular G A B L δ →
      1 ≤ L → L ≤ (3 / 2 : ℝ) ^ n * 4 →
      200 ≤ d → n * d + 4 * d ≤ δ →
      (∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj) (A' B' : Finset V) (δ' : ℕ),
        G' ≤ G ∧ d ≤ δ' ∧ IsAlmostBiregular G' A' B' 4 δ') ∨
      (∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj) (A' B' : Finset V),
        G' ≤ G ∧ IsAlmostBiregular G' A' B' (192 * (δ : ℝ) / (d : ℝ)) (d / 8)) := by
  intro n
  induction n with
  | zero =>
    intro G _ A B L δ d hbr _ hL _ hδ
    left
    exact ⟨G, inferInstance, A, B, δ, le_rfl, by omega, hbr.mono_L (by simpa using hL)⟩
  | succ n ih =>
    intro G _ A B L δ d hbr hL1 hLle hd200 hδ
    classical
    by_cases hL4 : L ≤ 4
    · left
      exact ⟨G, inferInstance, A, B, δ, le_rfl, by omega, hbr.mono_L hL4⟩
    push Not at hL4
    rcases hbr with ⟨hbip, hAne, hBne, hAB, hdegB, hdegA⟩
    have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
    have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
    have hδpos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (by omega : 0 < δ)
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    let D : ℝ := (δ : ℝ) * (B.card : ℝ) / (A.card : ℝ)
    have hDpos : 0 < D := by dsimp [D]; positivity
    let A_low : Finset V := A.filter (fun u => (G.degree u : ℝ) ≤ 4 * D)
    let A_high : Finset V := A \ A_low
    let B_low : Finset V := B.filter (fun v => d ≤ (G.neighborFinset v ∩ A_low).card)
    let B_high : Finset V := B \ B_low
    by_cases hBlow : B.card ≤ 2 * B_low.card
    · -- **Case A (`|B_low| ≥ |B| / 2`):** subsample `A_low` at `p = 1/4` via `bernWt` + `bern_chernoff_lower`!
      right
      have hBlow_pos : 0 < B_low.card := by have := Finset.card_pos.mpr hBne; omega
      let p : V → ℝ := fun u => if u ∈ A_low then (1 / 4 : ℝ) else 0
      have hp : ∀ u, 0 ≤ p u ∧ p u ≤ 1 := fun u => by dsimp [p]; split_ifs <;> norm_num
      let B' (S : Finset V) : Finset V := B_low.filter (fun v => d / 8 ≤ (S ∩ (G.neighborFinset v ∩ A_low)).card)
      -- For each `v ∈ B_low`, `P(v ∉ B'(S)) ≤ 1 / 8`:
      have hv_fail : ∀ v ∈ B_low,
          ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => v ∉ B' S), bernWt p S ≤ 1 / 8 := by
        intro v hv
        let Tv : Finset V := G.neighborFinset v ∩ A_low
        have hTv_ge : d ≤ Tv.card := (Finset.mem_filter.mp hv).2
        have hsub : (Finset.univ : Finset (Finset V)).filter (fun S => v ∉ B' S) ⊆
            (Finset.univ : Finset (Finset V)).filter
              (fun S => ((S ∩ Tv).card : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((1 / 4 : ℝ) * (Tv.card : ℝ))) := by
          intro S hS
          have hnot : v ∉ B' S := (Finset.mem_filter.mp hS).2
          have hlt : (S ∩ Tv).card < d / 8 := by
            by_contra hge; push Not at hge
            exact hnot (Finset.mem_filter.mpr ⟨hv, hge⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_⟩
          have h1 : ((S ∩ Tv).card : ℝ) ≤ ((d / 8 : ℕ) : ℝ) := by exact_mod_cast le_of_lt hlt
          have h2 : ((d / 8 : ℕ) : ℝ) ≤ (d : ℝ) / 8 := by
            have : 8 * (d / 8) ≤ d := Nat.mul_div_le d 8
            have : (8 : ℝ) * ((d / 8 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
            linarith
          have h3 : (d : ℝ) ≤ (Tv.card : ℝ) := by exact_mod_cast hTv_ge
          linarith
        have hsum_le : ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => v ∉ B' S), bernWt p S ≤
            ∑ S ∈ (Finset.univ : Finset (Finset V)).filter
              (fun S => ((S ∩ Tv).card : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((1 / 4 : ℝ) * (Tv.card : ℝ))), bernWt p S :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => bernWt_nonneg hp S)
        have hch := bern_chernoff_lower hp Tv (q := 1 / 4) (δ := 1 / 2) (by norm_num)
          (fun u hu => by dsimp [p]; simp only [(Finset.mem_inter.mp hu).2, ↓reduceIte]; exact le_rfl) (by norm_num) (by norm_num)
        have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 * ((1 / 4 : ℝ) * (Tv.card : ℝ)) / 4)) ≤ 1 / 8 := by
          have hTv_r : (200 : ℝ) ≤ (Tv.card : ℝ) := by exact_mod_cast (le_trans hd200 hTv_ge)
          have harg : -((1 / 2 : ℝ) ^ 2 * ((1 / 4 : ℝ) * (Tv.card : ℝ)) / 4) ≤ -3 := by linarith
          have h1 : Real.exp (-((1 / 2 : ℝ) ^ 2 * ((1 / 4 : ℝ) * (Tv.card : ℝ)) / 4)) ≤ Real.exp (-3) :=
            Real.exp_le_exp.mpr harg
          have h3 : (8 : ℝ) ≤ Real.exp 3 := by
            have hsum3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 3
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hsum3
            simp only [Nat.factorial, pow_zero, pow_one, div_one, zero_add, Nat.cast_one, Nat.cast_mul] at hsum3
            norm_num at hsum3; linarith
          have h4 : Real.exp (-3) ≤ 1 / 8 := by
            rw [Real.exp_neg, inv_eq_one_div]
            exact one_div_le_one_div_of_le (by norm_num) h3
          linarith
        linarith
      -- Compute `E[|B'(S)|] ≥ (7 / 8) * |B_low|`:
      have hEB' : (7 / 8 : ℝ) * (B_low.card : ℝ) ≤ ∑ S : Finset V, bernWt p S * ((B' S).card : ℝ) := by
        have hcard : ∀ S : Finset V, ((B' S).card : ℝ) = ∑ v ∈ B_low, if v ∈ B' S then (1 : ℝ) else 0 := by
          intro S; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          apply congrArg (Nat.cast (R := ℝ)); apply congrArg Finset.card
          ext v; simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
        simp_rw [hcard, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hper : ∀ v ∈ B_low, (7 / 8 : ℝ) ≤ ∑ S : Finset V, bernWt p S * (if v ∈ B' S then (1 : ℝ) else 0) := by
          intro v hv
          have hcomp : (∑ S : Finset V, bernWt p S * (if v ∈ B' S then (1 : ℝ) else 0)) +
              (∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => v ∉ B' S), bernWt p S) = 1 := by
            rw [Finset.sum_filter, ← Finset.sum_add_distrib]
            have h1 : ∀ S : Finset V,
                bernWt p S * (if v ∈ B' S then (1 : ℝ) else 0) + (if v ∉ B' S then bernWt p S else 0) =
                bernWt p S := fun S => by by_cases h : v ∈ B' S <;> simp [h]
            simp_rw [h1]; exact sum_bernWt_eq_one p
          linarith [hv_fail v hv]
        calc (7 / 8 : ℝ) * (B_low.card : ℝ)
            = ∑ _v ∈ B_low, (7 / 8 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum hper
      -- Compute `E[|S ∩ A_low|] ≤ (1 / 2) * |B_low|`:
      have hEA' : ∑ S : Finset V, bernWt p S * ((S ∩ A_low).card : ℝ) ≤ (1 / 2 : ℝ) * (B_low.card : ℝ) := by
        rw [sum_bernWt_card_inter p A_low]
        have hsq : ∑ u ∈ A_low, p u = ∑ _u ∈ A_low, (1 / 4 : ℝ) := Finset.sum_congr rfl (fun u hu => by dsimp [p]; simp only [hu, ↓reduceIte])
        rw [hsq, Finset.sum_const, nsmul_eq_mul]
        have h1 : (A_low.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : (A.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hAB
        have h3 : (B.card : ℝ) ≤ 2 * (B_low.card : ℝ) := by exact_mod_cast hBlow
        linarith
      -- Therefore `E[|B'(S)| - |S ∩ A_low| - (3 / 8) * |B_low|] ≥ 0`!
      have hE_diff : 0 ≤ ∑ S : Finset V,
          bernWt p S * (((B' S).card : ℝ) - ((S ∩ A_low).card : ℝ) - (3 / 8 : ℝ) * (B_low.card : ℝ)) := by
        have hrew : ∀ S : Finset V,
            bernWt p S * (((B' S).card : ℝ) - ((S ∩ A_low).card : ℝ) - (3 / 8 : ℝ) * (B_low.card : ℝ)) =
            bernWt p S * ((B' S).card : ℝ) - bernWt p S * ((S ∩ A_low).card : ℝ) -
              ((3 / 8 : ℝ) * (B_low.card : ℝ)) * bernWt p S := fun S => by ring
        simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_bernWt_eq_one]
        linarith
      have hex_S : ∃ S : Finset V,
          0 ≤ ((B' S).card : ℝ) - ((S ∩ A_low).card : ℝ) - (3 / 8 : ℝ) * (B_low.card : ℝ) := by
        by_contra hall; push Not at hall
        have hpos_wt : ∃ S₀ : Finset V, 0 < bernWt p S₀ := by
          by_contra h0; push Not at h0
          linarith [sum_bernWt_eq_one p, Finset.sum_nonpos (s := (Finset.univ : Finset (Finset V))) (fun S _ => h0 S)]
        obtain ⟨S₀, hS0⟩ := hpos_wt
        have hlt := mul_neg_of_pos_of_neg hS0 (hall S₀)
        have hle := Finset.sum_nonpos (s := (Finset.univ : Finset (Finset V)).erase S₀)
          (fun S _ => mul_nonpos_of_nonneg_of_nonpos (bernWt_nonneg hp S) (le_of_lt (hall S)))
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S₀)] at hE_diff
        linarith
      obtain ⟨S, hSgood⟩ := hex_S
      let A' : Finset V := S ∩ A_low
      let B'' : Finset V := B' S
      have hA'_sub : A' ⊆ A := Finset.inter_subset_right.trans (Finset.filter_subset _ _)
      have hB''_sub : B'' ⊆ B := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hdisj' : Disjoint A' B'' := hbip.1.mono hA'_sub hB''_sub
      have hdegB'' : ∀ v ∈ B'', d / 8 ≤ (G.neighborFinset v ∩ A').card := by
        intro v hv
        have h1 := (Finset.mem_filter.mp hv).2
        have heq : S ∩ (G.neighborFinset v ∩ A_low) = G.neighborFinset v ∩ A' := by
          ext u; simp [A', and_left_comm]
        rwa [← heq]
      obtain ⟨G', _, hG'_le, hG'_bip, hG'_degB⟩ := bipartite_trim_right_deg G A' B'' hdisj' (d / 8) hdegB''
      have hB''_card : (3 / 8 : ℝ) * (B_low.card : ℝ) ≤ (B''.card : ℝ) := by
        have : (0 : ℝ) ≤ (A'.card : ℝ) := Nat.cast_nonneg _
        linarith
      have hB''_ne : B''.Nonempty := Finset.card_pos.mp (by
        have hpos : (0 : ℝ) < (B_low.card : ℝ) := by exact_mod_cast hBlow_pos
        have : (0 : ℝ) < (B''.card : ℝ) := by linarith
        exact_mod_cast this)
      have hA'_le_B'' : A'.card ≤ B''.card := by
        have hpos : (0 : ℝ) ≤ (B_low.card : ℝ) := Nat.cast_nonneg _
        have : (A'.card : ℝ) ≤ (B''.card : ℝ) := by linarith
        exact_mod_cast this
      have hA'_ne : A'.Nonempty := by
        obtain ⟨v₀, hv0⟩ := hB''_ne
        have hpos : 0 < (G'.neighborFinset v₀).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hG'_degB v₀ hv0]; omega
        obtain ⟨u₀, hu0⟩ := Finset.card_pos.mp hpos
        rcases hG'_bip.2 v₀ u₀ ((SimpleGraph.mem_neighborFinset _ _ _).mp hu0) with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h (Finset.disjoint_right.mp hG'_bip.1 hv0)
        · exact ⟨u₀, h⟩
      refine ⟨G', inferInstance, A', B'', hG'_le, hG'_bip, hA'_ne, hB''_ne, hA'_le_B'', hG'_degB, ?_⟩
      intro u hu
      have huAlow : u ∈ A_low := (Finset.mem_inter.mp hu).2
      have hdeg_le : (G'.degree u : ℝ) ≤ 4 * D := by
        have h1 : (G'.degree u : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast SimpleGraph.degree_le_of_le hG'_le
        exact h1.trans (Finset.mem_filter.mp huAlow).2
      have hA'_pos : (0 : ℝ) < (A'.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA'_ne
      have hA'_le_A : (A'.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card hA'_sub
      have hB''_ge_B : (3 / 16 : ℝ) * (B.card : ℝ) ≤ (B''.card : ℝ) := by
        have : (B.card : ℝ) ≤ 2 * (B_low.card : ℝ) := by exact_mod_cast hBlow
        linarith
      have hd8_ge : (d : ℝ) / 9 ≤ ((d / 8 : ℕ) : ℝ) := by
        have h1 : d ≤ 8 * (d / 8) + 7 := by omega
        have h2 : (d : ℝ) ≤ 8 * ((d / 8 : ℕ) : ℝ) + 7 := by exact_mod_cast h1
        have h3 : (200 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd200
        linarith
      have h4D_le : 4 * D ≤ (192 * (δ : ℝ) / (d : ℝ)) * (((d / 8 : ℕ) : ℝ) * (B''.card : ℝ) / (A'.card : ℝ)) := by
        have hnum : (d : ℝ) / 9 * ((3 / 16 : ℝ) * (B.card : ℝ)) ≤ ((d / 8 : ℕ) : ℝ) * (B''.card : ℝ) :=
          mul_le_mul hd8_ge hB''_ge_B (by positivity) (Nat.cast_nonneg _)
        have hdiv1 : ((d / 8 : ℕ) : ℝ) * (B''.card : ℝ) / (A.card : ℝ) ≤
            ((d / 8 : ℕ) : ℝ) * (B''.card : ℝ) / (A'.card : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hA'_pos hA'_le_A
        have hdiv2 : (d : ℝ) / 9 * ((3 / 16 : ℝ) * (B.card : ℝ)) / (A.card : ℝ) ≤
            ((d / 8 : ℕ) : ℝ) * (B''.card : ℝ) / (A.card : ℝ) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hApos)
        have hchain := le_trans hdiv2 hdiv1
        have hmul := mul_le_mul_of_nonneg_left hchain (show (0 : ℝ) ≤ 192 * (δ : ℝ) / (d : ℝ) by positivity)
        have heq : (192 * (δ : ℝ) / (d : ℝ)) * ((d : ℝ) / 9 * ((3 / 16 : ℝ) * (B.card : ℝ)) / (A.card : ℝ)) = 4 * D := by
          dsimp [D]; field_simp; ring
        linarith
      linarith
    · -- **Case B (`|B_high| > |B| / 2`):** pass to `(A_high, B_high)` with `δ' = δ - d` and `L' = (2/3) * L`, apply `ih`!
      push Not at hBlow
      have hBhigh_ge : B.card ≤ 2 * B_high.card := by
        have hsum : B_low.card + B_high.card = B.card := by
          have hsub_low : B_low ⊆ B := Finset.filter_subset _ _
          have := Finset.card_sdiff_add_card_eq_card hsub_low
          dsimp [B_high]; omega
        omega
      have hBhigh_ne : B_high.Nonempty := Finset.card_pos.mp (by have := Finset.card_pos.mpr hBne; omega)
      have hdegBhigh : ∀ v ∈ B_high, δ - d ≤ (G.neighborFinset v ∩ A_high).card := by
        intro v hv
        have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
        have hvnot : v ∉ B_low := (Finset.mem_sdiff.mp hv).2
        have hlow_lt : (G.neighborFinset v ∩ A_low).card < d := by
          by_contra hge; push Not at hge
          exact hvnot (Finset.mem_filter.mpr ⟨hvB, hge⟩)
        have hsubA : G.neighborFinset v ⊆ A := fun u hu => by
          rcases hbip.2 v u ((SimpleGraph.mem_neighborFinset _ _ _).mp hu) with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h (Finset.disjoint_right.mp hbip.1 hvB)
          · exact h
        have hpart : G.neighborFinset v = (G.neighborFinset v ∩ A_low) ∪ (G.neighborFinset v ∩ A_high) := by
          ext u; simp only [Finset.mem_union, Finset.mem_inter, A_high, Finset.mem_sdiff]
          constructor
          · intro hu; by_cases hl : u ∈ A_low
            · exact Or.inl ⟨hu, hl⟩
            · exact Or.inr ⟨hu, hsubA hu, hl⟩
          · rintro (⟨hu, _⟩ | ⟨hu, _, _⟩) <;> exact hu
        have hdisj_v : Disjoint (G.neighborFinset v ∩ A_low) (G.neighborFinset v ∩ A_high) :=
          Finset.disjoint_left.mpr (fun u h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2)
        have hcard_eq : G.degree v = (G.neighborFinset v ∩ A_low).card + (G.neighborFinset v ∩ A_high).card := by
          conv_lhs => rw [← SimpleGraph.card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj_v]
        rw [hdegB v hvB] at hcard_eq; omega
      have hdisj_h : Disjoint A_high B_high :=
        hbip.1.mono Finset.sdiff_subset Finset.sdiff_subset
      obtain ⟨G₁, _, hG1_le, hG1_bip, hG1_degB⟩ := bipartite_trim_right_deg G A_high B_high hdisj_h (δ - d) hdegBhigh
      have hAhigh_ne : A_high.Nonempty := by
        obtain ⟨v₀, hv0⟩ := hBhigh_ne
        have hpos : 0 < (G₁.neighborFinset v₀).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hG1_degB v₀ hv0]; omega
        obtain ⟨u₀, hu0⟩ := Finset.card_pos.mp hpos
        rcases hG1_bip.2 v₀ u₀ ((SimpleGraph.mem_neighborFinset _ _ _).mp hu0) with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h (Finset.disjoint_right.mp hG1_bip.1 hv0)
        · exact ⟨u₀, h⟩
      -- Prove `4 * |A_high| ≤ |A|`:
      have hAhigh_small : 4 * (A_high.card : ℝ) ≤ (A.card : ℝ) := by
        have hsum_h : 4 * D * (A_high.card : ℝ) ≤ ∑ u ∈ A_high, (G.degree u : ℝ) := by
          calc 4 * D * (A_high.card : ℝ) = ∑ _u ∈ A_high, (4 * D) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ∑ u ∈ A_high, (G.degree u : ℝ) := Finset.sum_le_sum (fun u hu => by
                have huA : u ∈ A := (Finset.mem_sdiff.mp hu).1
                have hunot : u ∉ A_low := (Finset.mem_sdiff.mp hu).2
                by_contra hlt; push Not at hlt
                exact hunot (Finset.mem_filter.mpr ⟨huA, le_of_lt hlt⟩))
        have hsum_le : ∑ u ∈ A_high, (G.degree u : ℝ) ≤ ∑ u ∈ A, (G.degree u : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.cast_nonneg _)
        have hsum_tot : ∑ u ∈ A, (G.degree u : ℝ) = D * (A.card : ℝ) := by
          have h1 := bipartite_sum_degrees_left G hbip
          have h2 := bipartite_sum_degrees_right G hbip
          have h3 : ∑ v ∈ B, G.degree v = B.card * δ := by
            rw [Finset.sum_congr rfl (fun v hv => hdegB v hv), Finset.sum_const, smul_eq_mul]
          have h4 : ∑ u ∈ A, G.degree u = δ * B.card := by rw [h1, ← h2, h3, mul_comm]
          have h4_r : (∑ u ∈ A, (G.degree u : ℝ)) = (δ : ℝ) * (B.card : ℝ) := by exact_mod_cast h4
          rw [h4_r]; dsimp [D]; field_simp
        nlinarith
      have hAhigh_le_Bhigh : A_high.card ≤ B_high.card := by
        have h1 : 4 * A_high.card ≤ A.card := by exact_mod_cast hAhigh_small
        omega
      -- Show `D₁ ≥ (3 / 2) * D`!
      have hD1_ge : (3 / 2 : ℝ) * D ≤ ((δ - d : ℕ) : ℝ) * (B_high.card : ℝ) / (A_high.card : ℝ) := by
        have hAhigh_pos : (0 : ℝ) < (A_high.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAhigh_ne
        have hδsub : (3 / 4 : ℝ) * (δ : ℝ) ≤ ((δ - d : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          have : 4 * (d : ℝ) ≤ (δ : ℝ) := by exact_mod_cast (by omega : 4 * d ≤ δ)
          linarith
        have hBh_r : (B.card : ℝ) / 2 ≤ (B_high.card : ℝ) := by
          have : (B.card : ℝ) ≤ 2 * (B_high.card : ℝ) := by exact_mod_cast hBhigh_ge
          linarith
        have hnum : (3 / 4 : ℝ) * (δ : ℝ) * ((B.card : ℝ) / 2) ≤ ((δ - d : ℕ) : ℝ) * (B_high.card : ℝ) :=
          mul_le_mul hδsub hBh_r (by positivity) (Nat.cast_nonneg _)
        rw [le_div_iff₀ hAhigh_pos]
        have h1 : (3 / 2 : ℝ) * D * (A_high.card : ℝ) ≤ (3 / 2 : ℝ) * D * ((A.card : ℝ) / 4) := by
          nlinarith
        have h2 : (3 / 2 : ℝ) * D * ((A.card : ℝ) / 4) = (3 / 4 : ℝ) * (δ : ℝ) * ((B.card : ℝ) / 2) := by
          dsimp [D]; field_simp
        linarith
      have hG1_br : IsAlmostBiregular G₁ A_high B_high (max 1 ((2 / 3 : ℝ) * L)) (δ - d) := by
        refine ⟨hG1_bip, hAhigh_ne, hBhigh_ne, hAhigh_le_Bhigh, hG1_degB, ?_⟩
        intro u hu
        have h1 : (G₁.degree u : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast SimpleGraph.degree_le_of_le hG1_le
        have h2 := hdegA u (Finset.mem_sdiff.mp hu).1
        have h3 : L * D ≤ ((2 / 3 : ℝ) * L) * (((δ - d : ℕ) : ℝ) * (B_high.card : ℝ) / (A_high.card : ℝ)) := by
          nlinarith
        have h4 : ((2 / 3 : ℝ) * L) * (((δ - d : ℕ) : ℝ) * (B_high.card : ℝ) / (A_high.card : ℝ)) ≤
            max 1 ((2 / 3 : ℝ) * L) * (((δ - d : ℕ) : ℝ) * (B_high.card : ℝ) / (A_high.card : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        linarith
      have hL'_le : max 1 ((2 / 3 : ℝ) * L) ≤ (3 / 2 : ℝ) ^ n * 4 := by
        apply max_le
        · have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          linarith
        · rw [pow_succ] at hLle; linarith
      rcases ih G₁ A_high B_high (max 1 ((2 / 3 : ℝ) * L)) (δ - d) d hG1_br (le_max_left _ _) hL'_le hd200 (by rw [Nat.succ_mul] at hδ; omega) with
        ⟨G', _, A', B', δ', hle, hd', hbr'⟩ | ⟨G', _, A', B', hle, hbr'⟩
      · left; exact ⟨G', inferInstance, A', B', δ', hle.trans hG1_le, hd', hbr'⟩
      · right
        have hL_mono : 192 * ((δ - d : ℕ) : ℝ) / (d : ℝ) ≤ 192 * (δ : ℝ) / (d : ℝ) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hdpos)
          have : ((δ - d : ℕ) : ℝ) ≤ (δ : ℝ) := by exact_mod_cast Nat.sub_le δ d
          linarith
        exact ⟨G', inferInstance, A', B', hle.trans hG1_le, hbr'.mono_L hL_mono⟩

/-- Convenience wrapper for one round of `almost_bireg_step_down`, picking `n` and `d` automatically. -/
lemma almost_bireg_one_round {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (L : ℝ) (δ : ℕ)
    (hL : 1 ≤ L) (hbr : IsAlmostBiregular G A B L δ)
    (hδ : 4000 * (Real.log (2 * L) / Real.log 2 + 2) ≤ (δ : ℝ)) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj) (A' B' : Finset V) (δ' : ℕ),
      G' ≤ G ∧
      IsAlmostBiregular G' A' B' (max 4 (4000 * (Real.log (2 * L) / Real.log 2 + 2))) δ' ∧
      (δ : ℝ) / (200 * (Real.log (2 * L) / Real.log 2 + 2)) ≤ (δ' : ℝ) := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let x : ℝ := Real.log (2 * L) / Real.log 2
  have hx_ge1 : 1 ≤ x := by
    dsimp [x]; rw [le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) (by linarith)
  let n : ℕ := 2 * Nat.ceil x + 1
  -- Show `L ≤ (3 / 2)^n * 4`: since `(3/2)^2 = 9/4 > 2`, `(3/2)^(2 m) ≥ 2^m ≥ 2^x = 2 L ≥ L`!
  have hL_le : L ≤ (3 / 2 : ℝ) ^ n * 4 := by
    have hpow2 : L ≤ (2 : ℝ) ^ (Nat.ceil x) := by
      have h1 : 2 * L = Real.exp (Real.log (2 * L)) := (Real.exp_log (by linarith)).symm
      have h2 : Real.log (2 * L) ≤ (Nat.ceil x : ℝ) * Real.log 2 := by
        have hcx : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
        dsimp [x] at hcx; rwa [div_le_iff₀ hlog2_pos] at hcx
      have h3 : 2 * L ≤ Real.exp ((Nat.ceil x : ℝ) * Real.log 2) := by
        rw [h1]; exact Real.exp_le_exp.mpr h2
      have h4 : Real.exp ((Nat.ceil x : ℝ) * Real.log 2) = (2 : ℝ) ^ (Nat.ceil x) := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      linarith
    have h32 : (2 : ℝ) ^ (Nat.ceil x) ≤ (3 / 2 : ℝ) ^ (2 * Nat.ceil x) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2) _
    have h32' : (3 / 2 : ℝ) ^ (2 * Nat.ceil x) ≤ (3 / 2 : ℝ) ^ n * 4 := by
      dsimp [n]; rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (2 * Nat.ceil x)]
    linarith
  have hn_le : (n + 4 : ℝ) ≤ 4 * (x + 2) := by
    have hcx : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    dsimp [n]; push_cast; linarith
  let d : ℕ := δ / (n + 4)
  have hn4_pos : 0 < n + 4 := by omega
  have hd_ge200 : 200 ≤ d := by
    dsimp [d]; rw [Nat.le_div_iff_mul_le hn4_pos]
    have h1 : (200 : ℝ) * ((n + 4 : ℕ) : ℝ) ≤ (δ : ℝ) := by
      have : ((n + 4 : ℕ) : ℝ) = (n : ℝ) + 4 := by push_cast; rfl
      rw [this]; nlinarith
    exact_mod_cast h1
  have hnd_le : n * d + 4 * d ≤ δ := by
    have h1 : (n + 4) * d ≤ δ := Nat.mul_div_le δ (n + 4)
    linarith
  have hd_lb : (δ : ℝ) / (8 * (x + 2)) ≤ (d : ℝ) := by
    have h1 : δ < (n + 4) * (d + 1) := Nat.lt_mul_div_succ δ hn4_pos
    have h2 : (δ : ℝ) < ((n : ℝ) + 4) * ((d : ℝ) + 1) := by exact_mod_cast h1
    have h3 : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by
      have : (200 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge200
      linarith
    have h4 : (δ : ℝ) ≤ 4 * (x + 2) * (2 * (d : ℝ)) := by nlinarith
    rw [div_le_iff₀ (by linarith)]; linarith
  have hδ_div_d : (δ : ℝ) / (d : ℝ) ≤ 8 * (x + 2) := by
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    rw [div_le_iff₀ hdpos]
    rw [div_le_iff₀ (by linarith)] at hd_lb
    linarith
  rcases almost_bireg_step_down n G A B L δ d hbr hL hL_le hd_ge200 hnd_le with
    ⟨G', _, A', B', δ', hle, hd', hbr'⟩ | ⟨G', _, A', B', hle, hbr'⟩
  · refine ⟨G', inferInstance, A', B', δ', hle, hbr'.mono_L (le_max_left _ _), ?_⟩
    have h1 : (δ : ℝ) / (200 * (x + 2)) ≤ (δ : ℝ) / (8 * (x + 2)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
    have h2 : (d : ℝ) ≤ (δ' : ℝ) := by exact_mod_cast hd'
    linarith
  · refine ⟨G', inferInstance, A', B', d / 8, hle, ?_, ?_⟩
    · refine hbr'.mono_L (le_trans ?_ (le_max_right _ _))
      have : 192 * (δ : ℝ) / (d : ℝ) = 192 * ((δ : ℝ) / (d : ℝ)) := by ring
      rw [this]; linarith
    · have hd8 : (d : ℝ) / 9 ≤ ((d / 8 : ℕ) : ℝ) := by
        have h1 : d ≤ 8 * (d / 8) + 7 := by omega
        have h2 : (d : ℝ) ≤ 8 * ((d / 8 : ℕ) : ℝ) + 7 := by exact_mod_cast h1
        have h3 : (200 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge200
        linarith
      have h1 : (δ : ℝ) / (200 * (x + 2)) ≤ (δ : ℝ) / (72 * (x + 2)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
      have h2 : (δ : ℝ) / (72 * (x + 2)) = ((δ : ℝ) / (8 * (x + 2))) / 9 := by field_simp; ring
      linarith

/-- Elementary growth bound: `40000 * (y + 16)^3 ≤ 2^y` for all real `y ≥ 33`. -/
lemma poly_le_two_pow_of_ge_32 {y : ℝ} (hy : 33 ≤ y) :
    (40000 : ℝ) * (y + 16) ^ 3 ≤ (2 : ℝ) ^ y := by
  have hnat : ∀ m : ℕ, 33 ≤ m → 40000 * (m + 17) ^ 3 ≤ 2 ^ m := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction k with
    | zero => norm_num
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 : (33 + k + 1 + 17) ^ 3 ≤ 2 * (33 + k + 17) ^ 3 := by
        have ha : 50 ≤ 33 + k + 17 := by omega
        set a := 33 + k + 17
        have hstep : (a + 1) ^ 3 ≤ 2 * a ^ 3 := by
          have hz : ((a + 1 : ℕ) : ℤ) ^ 3 ≤ 2 * (a : ℤ) ^ 3 := by
            have haz : (50 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
            have hdiff : 2 * (a : ℤ) ^ 3 - ((a + 1 : ℕ) : ℤ) ^ 3 =
                (a : ℤ) ^ 2 * ((a : ℤ) - 3) - 3 * (a : ℤ) - 1 := by push_cast; ring
            have h1 : 47 * (a : ℤ) ^ 2 ≤ (a : ℤ) ^ 2 * ((a : ℤ) - 3) := by nlinarith [sq_nonneg (a : ℤ)]
            have h2 : 50 * (a : ℤ) ≤ (a : ℤ) ^ 2 := by nlinarith
            linarith
          exact_mod_cast hz
        simpa [a, add_assoc] using hstep
      calc 40000 * (33 + (k + 1) + 17) ^ 3
          ≤ 40000 * (2 * (33 + k + 17) ^ 3) := by exact Nat.mul_le_mul_left 40000 (by simpa [add_assoc] using h2)
        _ = 2 * (40000 * (33 + k + 17) ^ 3) := by ring
        _ ≤ 2 * 2 ^ (33 + k) := Nat.mul_le_mul_left 2 h1
        _ = 2 ^ (33 + (k + 1)) := by rw [← add_assoc, pow_succ, mul_comm]
  let m : ℕ := Nat.floor y
  have hm32 : 33 ≤ m := Nat.le_floor (by exact_mod_cast hy)
  have hm_le : (m : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt : y < (m : ℝ) + 1 := Nat.lt_floor_add_one y
  have h1 : (40000 : ℝ) * (y + 16) ^ 3 ≤ (40000 : ℝ) * ((m : ℝ) + 17) ^ 3 := by
    have hpow := pow_le_pow_left₀ (by linarith) (by linarith : y + 16 ≤ (m : ℝ) + 17) 3
    linarith
  have h2 : (40000 : ℝ) * ((m : ℝ) + 17) ^ 3 ≤ (2 : ℝ) ^ m := by exact_mod_cast hnat m hm32
  have h3 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ y := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_le
  linarith

/-- **Iterated `L`-Reduction to Constant `L₀ = 2^17` (`[JS23]` Lemma 3.5 replacement):**
Any `(L, δ)`-almost-biregular graph (`1 ≤ L`) with `10^10 * (log₂(2L) + 2)^(3/2) * 1000 ≤ δ`
contains a `(2^17, δ')`-almost-biregular subgraph with `δ / (10^10 * (log₂(2L) + 2)^(3/2)) ≤ δ'`. -/
lemma almost_bireg_to_const {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (M : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (L : ℝ) (δ : ℕ),
      L ≤ (M : ℝ) → 1 ≤ L → IsAlmostBiregular G A B L δ →
      (10 ^ 10 : ℝ) * (Real.log (2 * L) / Real.log 2 + 2) ^ (3 / 2 : ℝ) * 1000 ≤ (δ : ℝ) →
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj) (A' B' : Finset V) (δ' : ℕ),
        G' ≤ G ∧
        IsAlmostBiregular G' A' B' (2 ^ 17 : ℝ) δ' ∧
        (δ : ℝ) / ((10 ^ 10 : ℝ) * (Real.log (2 * L) / Real.log 2 + 2) ^ (3 / 2 : ℝ)) ≤ (δ' : ℝ) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro G _ A B L δ hLM hL1 hbr hδ
    classical
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let x : ℝ := Real.log (2 * L) / Real.log 2
    have hx_ge1 : 1 ≤ x := by
      dsimp [x]; rw [le_div_iff₀ hlog2_pos, one_mul]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hxp2_ge3 : 3 ≤ x + 2 := by linarith
    have hrpow_ge1 : (1 : ℝ) ≤ (x + 2) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hrpow_ge_lin : x + 2 ≤ (x + 2) ^ (3 / 2 : ℝ) := by
      calc x + 2 = (x + 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (x + 2) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    -- Case 1: `L ≤ 2^17` already!
    by_cases hL_small : L ≤ (2 ^ 17 : ℝ)
    · refine ⟨G, inferInstance, A, B, δ, le_rfl, hbr.mono_L hL_small, ?_⟩
      exact div_le_self (Nat.cast_nonneg _) (by nlinarith)
    push Not at hL_small
    -- Do Round 1 via `almost_bireg_one_round`:
    have hδ1_req : 4000 * (x + 2) ≤ (δ : ℝ) := by nlinarith
    obtain ⟨G₁, _, A₁, B₁, δ₁, hG1_le, hbr1, hδ1_ge⟩ := almost_bireg_one_round G A B L δ hL1 hbr hδ1_req
    let L₁ : ℝ := max 4 (4000 * (x + 2))
    have hL1_ge4 : 4 ≤ L₁ := le_max_left _ _
    have hL1_eq : L₁ = 4000 * (x + 2) := max_eq_right (by linarith)
    -- If `L₁ ≤ 2^17`, we are done after 1 round!
    by_cases hL1_small : L₁ ≤ (2 ^ 17 : ℝ)
    · refine ⟨G₁, inferInstance, A₁, B₁, δ₁, hG1_le, hbr1.mono_L hL1_small, ?_⟩
      have hden : 200 * (x + 2) ≤ (10 ^ 10 : ℝ) * (x + 2) ^ (3 / 2 : ℝ) := by nlinarith
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden).trans hδ1_ge
    push Not at hL1_small
    -- Case 2: `x ≤ 2^32` → at most 2 more rounds drop `L` below `2^17` with constant factor `9200 * 3800`!
    by_cases hx_mid : x ≤ (2 ^ 33 : ℝ)
    · -- `L₁ = 4000 * (x + 2) ≤ 4000 * (2^33 + 2) ≤ 2^46`, so `log₂(2 L₁) ≤ 47`:
      have hx1_le : Real.log (2 * L₁) / Real.log 2 ≤ 47 := by
        rw [div_le_iff₀ hlog2_pos]
        have h1 : 2 * L₁ ≤ (2 : ℝ) ^ (47 : ℕ) := by rw [hL1_eq]; norm_num at hx_mid ⊢; linarith
        calc Real.log (2 * L₁) ≤ Real.log ((2 : ℝ) ^ (47 : ℕ)) := Real.log_le_log (by linarith) h1
          _ = 47 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have hδ2_req : 4000 * (Real.log (2 * L₁) / Real.log 2 + 2) ≤ (δ₁ : ℝ) := by
        have h1 : (δ : ℝ) / (200 * (x + 2)) ≥ 5 * 10 ^ 10 := by
          rw [ge_iff_le, le_div_iff₀ (by linarith)]
          nlinarith
        linarith
      obtain ⟨G₂, _, A₂, B₂, δ₂, hG2_le, hbr2, hδ2_ge⟩ :=
        almost_bireg_one_round G₁ A₁ B₁ L₁ δ₁ (by linarith) hbr1 hδ2_req
      let L₂ : ℝ := max 4 (4000 * (Real.log (2 * L₁) / Real.log 2 + 2))
      have hL2_ge4 : 4 ≤ L₂ := le_max_left _ _
      have hL2_le : L₂ ≤ 4000 * 49 := by
        dsimp [L₂]; apply max_le <;> linarith
      have hx2_le : Real.log (2 * L₂) / Real.log 2 ≤ 19 := by
        rw [div_le_iff₀ hlog2_pos]
        have h1 : 2 * L₂ ≤ (2 : ℝ) ^ (19 : ℕ) := by norm_num; linarith
        calc Real.log (2 * L₂) ≤ Real.log ((2 : ℝ) ^ (19 : ℕ)) := Real.log_le_log (by linarith) h1
          _ = 19 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have hδ2_lb : (δ : ℝ) / (200 * 49 * 200 * (x + 2)) ≤ (δ₂ : ℝ) := by
        have h1 : (δ₁ : ℝ) / (200 * 49) ≤ (δ₁ : ℝ) / (200 * (Real.log (2 * L₁) / Real.log 2 + 2)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _)
            (by have : 0 ≤ Real.log (2 * L₁) / Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog2_pos); linarith)
            (by linarith)
        have h2 : (δ : ℝ) / (200 * 49 * 200 * (x + 2)) = ((δ : ℝ) / (200 * (x + 2))) / (200 * 49) := by field_simp
        have h3 : ((δ : ℝ) / (200 * (x + 2))) / (200 * 49) ≤ (δ₁ : ℝ) / (200 * 49) :=
          div_le_div_of_nonneg_right hδ1_ge (by norm_num)
        linarith
      have hδ3_req : 4000 * (Real.log (2 * L₂) / Real.log 2 + 2) ≤ (δ₂ : ℝ) := by
        have h1 : (δ : ℝ) / (200 * 49 * 200 * (x + 2)) ≥ 5 * 10 ^ 6 := by
          rw [ge_iff_le, le_div_iff₀ (by linarith)]
          nlinarith
        linarith
      obtain ⟨G₃, _, A₃, B₃, δ₃, hG3_le, hbr3, hδ3_ge⟩ :=
        almost_bireg_one_round G₂ A₂ B₂ L₂ δ₂ (le_trans (by norm_num) (le_max_left _ _)) hbr2 hδ3_req
      have hL3_le : max 4 (4000 * (Real.log (2 * L₂) / Real.log 2 + 2)) ≤ (2 ^ 17 : ℝ) := by
        apply max_le <;> [norm_num; (norm_num; linarith)]
      refine ⟨G₃, inferInstance, A₃, B₃, δ₃, hG3_le.trans (hG2_le.trans hG1_le), hbr3.mono_L hL3_le, ?_⟩
      have h1 : (δ₂ : ℝ) / (200 * 21) ≤ (δ₂ : ℝ) / (200 * (Real.log (2 * L₂) / Real.log 2 + 2)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (by have : 0 ≤ Real.log (2 * L₂) / Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog2_pos); linarith)
          (by linarith)
      have h2 : (δ : ℝ) / (200 * 21 * (200 * 49 * 200 * (x + 2))) ≤ (δ₃ : ℝ) := by
        have h3 : (δ : ℝ) / (200 * 21 * (200 * 49 * 200 * (x + 2))) =
            ((δ : ℝ) / (200 * 49 * 200 * (x + 2))) / (200 * 21) := by field_simp
        have h4 := div_le_div_of_nonneg_right hδ2_lb (by norm_num : (0 : ℝ) ≤ 200 * 21)
        linarith
      have hden : 200 * 21 * (200 * 49 * 200 * (x + 2)) ≤ (10 ^ 10 : ℝ) * (x + 2) ^ (3 / 2 : ℝ) := by
        have : 200 * 21 * (200 * 49 * 200 * (x + 2)) = 8232000000 * (x + 2) := by ring
        rw [this]; nlinarith
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden).trans h2
    -- Case 3: `x > 2^32` → apply strong induction hypothesis `ih` to `M₁ = Nat.ceil L₁ < M`!
    push Not at hx_mid
    let x₁ : ℝ := Real.log (2 * L₁) / Real.log 2
    -- Prove `200 * (x + 2) * (x₁ + 2)^(3/2) ≤ (x + 2)^(3/2)`, i.e. `40000 * (x₁ + 2)^3 ≤ x + 2`!
    have hkey : 200 * (x + 2) * (x₁ + 2) ^ (3 / 2 : ℝ) ≤ (x + 2) ^ (3 / 2 : ℝ) := by
      let y : ℝ := Real.log x / Real.log 2
      have hy32 : 33 ≤ y := by
        dsimp [y]; rw [le_div_iff₀ hlog2_pos]
        calc 33 * Real.log 2 = Real.log ((2 : ℝ) ^ (33 : ℕ)) := by rw [Real.log_pow]; norm_num
          _ ≤ Real.log x := Real.log_le_log (by norm_num) (le_of_lt hx_mid)
      have hx_eq : x = (2 : ℝ) ^ y := by
        dsimp [y]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ (ne_of_gt hlog2_pos),
          Real.exp_log (by linarith)]
      have hx1_le : x₁ + 2 ≤ y + 16 := by
        dsimp [x₁, y]
        rw [hL1_eq]
        have h1 : 2 * (4000 * (x + 2)) ≤ (2 : ℝ) ^ (14 : ℕ) * x := by
          norm_num at hx_mid ⊢; linarith
        have h2 : Real.log (2 * (4000 * (x + 2))) ≤ 14 * Real.log 2 + Real.log x := by
          calc Real.log (2 * (4000 * (x + 2)))
              ≤ Real.log ((2 : ℝ) ^ (14 : ℕ) * x) := Real.log_le_log (by positivity) h1
            _ = Real.log ((2 : ℝ) ^ (14 : ℕ)) + Real.log x := Real.log_mul (by norm_num) (by linarith)
            _ = 14 * Real.log 2 + Real.log x := by rw [Real.log_pow]; norm_num
        have : Real.log (2 * (4000 * (x + 2))) / Real.log 2 ≤ 14 + Real.log x / Real.log 2 := by
          rw [div_le_iff₀ hlog2_pos, add_mul, div_mul_cancel₀ _ (ne_of_gt hlog2_pos)]; linarith
        linarith
      have hcube : (40000 : ℝ) * (x₁ + 2) ^ 3 ≤ x + 2 := by
        have h1 := poly_le_two_pow_of_ge_32 hy32
        have h2 : (x₁ + 2) ^ 3 ≤ (y + 16) ^ 3 :=
          pow_le_pow_left₀ (by have : 0 ≤ x₁ := div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog2_pos); linarith) hx1_le 3
        linarith
      have hsqrt : 200 * (x₁ + 2) ^ (3 / 2 : ℝ) ≤ (x + 2) ^ (1 / 2 : ℝ) := by
        have h1 : (200 * (x₁ + 2) ^ (3 / 2 : ℝ)) ^ 2 ≤ ((x + 2) ^ (1 / 2 : ℝ)) ^ 2 := by
          have hx1_nn : 0 ≤ x₁ + 2 := by
            have : 0 ≤ x₁ := div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog2_pos); linarith
          rw [mul_pow, ← Real.rpow_natCast ((x₁ + 2) ^ (3 / 2 : ℝ)), ← Real.rpow_natCast ((x + 2) ^ (1 / 2 : ℝ)),
            ← Real.rpow_mul hx1_nn, ← Real.rpow_mul (by linarith)]
          norm_num; exact hcube
        exact le_of_sq_le_sq h1 (Real.rpow_nonneg (by linarith) _)
      have hmul := mul_le_mul_of_nonneg_left hsqrt (show (0 : ℝ) ≤ x + 2 by linarith)
      have hrhs : (x + 2) * (x + 2) ^ (1 / 2 : ℝ) = (x + 2) ^ (3 / 2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (x + 2)]
        rw [← Real.rpow_add (by linarith)]; norm_num
      linarith
    -- Also show `Nat.ceil L₁ < M` (since `L₁ = 4000 * (x + 2) < 2^(x - 1) - 1 = L - 1 < M`)!
    have hL1_lt_L : L₁ + 1 < L := by
      have h2L : 2 * L = (2 : ℝ) ^ x := by
        dsimp [x]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ (ne_of_gt hlog2_pos),
          Real.exp_log (by linarith)]
      have hpoly := poly_le_two_pow_of_ge_32 (by norm_num at hx_mid ⊢; linarith : (33 : ℝ) ≤ x)
      rw [hL1_eq]
      have h1 : 2 * (4000 * (x + 2) + 1) < (40000 : ℝ) * (x + 16) ^ 3 := by
        have hx16 : (1 : ℝ) ≤ x + 16 := by linarith
        have hcub : x + 16 ≤ (x + 16) ^ 3 := by nlinarith [sq_nonneg (x + 16)]
        nlinarith
      linarith
    let M₁ : ℕ := Nat.ceil L₁
    have hM1_lt : M₁ < M := by
      have h1 : (M₁ : ℝ) < L₁ + 1 := Nat.ceil_lt_add_one (by linarith)
      have h2 : (M₁ : ℝ) < (M : ℝ) := by linarith
      exact_mod_cast h2
    have hδ1_ih : (10 ^ 10 : ℝ) * (x₁ + 2) ^ (3 / 2 : ℝ) * 1000 ≤ (δ₁ : ℝ) := by
      have h1 : (10 ^ 10 : ℝ) * (x₁ + 2) ^ (3 / 2 : ℝ) * 1000 ≤ (δ : ℝ) / (200 * (x + 2)) := by
        rw [le_div_iff₀ (by linarith)]
        have h2 := mul_le_mul_of_nonneg_left hkey (show (0 : ℝ) ≤ (10 ^ 10 : ℝ) * 1000 by positivity)
        linarith
      linarith
    obtain ⟨G', _, A', B', δ', hG'_le, hbr', hδ'_ge⟩ :=
      ih M₁ hM1_lt G₁ A₁ B₁ L₁ δ₁ (Nat.le_ceil L₁) (by linarith) hbr1 hδ1_ih
    refine ⟨G', inferInstance, A', B', δ', hG'_le.trans hG1_le, hbr', ?_⟩
    have hx1_pos : 0 < x₁ + 2 := by
      have : 0 ≤ x₁ := div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog2_pos)
      linarith
    have h1 : (δ : ℝ) / (200 * (x + 2) * ((10 ^ 10 : ℝ) * (x₁ + 2) ^ (3 / 2 : ℝ))) ≤ (δ' : ℝ) := by
      rw [← div_div]
      exact (div_le_div_of_nonneg_right hδ1_ge (by positivity)).trans hδ'_ge
    have hden : 200 * (x + 2) * ((10 ^ 10 : ℝ) * (x₁ + 2) ^ (3 / 2 : ℝ)) ≤
        (10 ^ 10 : ℝ) * (x + 2) ^ (3 / 2 : ℝ) := by linarith
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden).trans h1

/-- **Almost-Biregular to `k`-Regular Subgraph (`[JS23]` Lemma 3.5 + Lemma 3.6 + `[CJMM24]` Thm 1.11):**
Any `(L, δ)`-almost-biregular graph (`1 ≤ L`) with
`10^42 * (k : ℝ) * (log₂(2L) + 2)^(3/2) ≤ δ` (`k ≥ 1`) contains a `k`-regular subgraph! -/
theorem almost_bireg_to_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (L : ℝ) (δ k : ℕ)
    (hL : 1 ≤ L) (hk : 1 ≤ k) (hbr : IsAlmostBiregular G A B L δ)
    (hδ : (10 ^ 42 : ℝ) * (k : ℝ) * (Real.log (2 * L) / Real.log 2 + 2) ^ (3 / 2 : ℝ) ≤ (δ : ℝ)) :
    HasKRegularSubgraph G k := by
  classical
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrpow_pos : 0 < (Real.log (2 * L) / Real.log 2 + 2) ^ (3 / 2 : ℝ) := by
    have : 0 ≤ Real.log (2 * L) / Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog2_pos)
    exact Real.rpow_pos_of_pos (by linarith) _
  have hδ_const : (10 ^ 10 : ℝ) * (Real.log (2 * L) / Real.log 2 + 2) ^ (3 / 2 : ℝ) * 1000 ≤ (δ : ℝ) := by
    have h1 : (10 ^ 10 : ℝ) * 1000 ≤ (10 ^ 42 : ℝ) * (k : ℝ) := by nlinarith
    nlinarith
  obtain ⟨G₁, _, A₁, B₁, δ₁, hG1_le, hbr1, hδ1_ge⟩ :=
    almost_bireg_to_const (Nat.ceil L) G A B L δ (Nat.le_ceil L) hL hbr hδ_const
  -- Notice `δ₁ ≥ 10^32 * k`!
  have hδ1_large : (10 ^ 32 : ℝ) * (k : ℝ) ≤ (δ₁ : ℝ) := by
    have h1 : (10 ^ 32 : ℝ) * (k : ℝ) ≤ (δ : ℝ) / ((10 ^ 10 : ℝ) * (Real.log (2 * L) / Real.log 2 + 2) ^ (3 / 2 : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have : (10 ^ 32 : ℝ) * (k : ℝ) * ((10 ^ 10 : ℝ) * (Real.log (2 * L) / Real.log 2 + 2) ^ (3 / 2 : ℝ)) =
          (10 ^ 42 : ℝ) * (k : ℝ) * (Real.log (2 * L) / Real.log 2 + 2) ^ (3 / 2 : ℝ) := by ring
      linarith
    linarith
  have hδ1_pos : 1 ≤ δ₁ := by
    have : (1 : ℝ) ≤ (δ₁ : ℝ) := by nlinarith
    exact_mod_cast this
  obtain ⟨W, G₂, _, hWne, hG2_le, hG2_supp, hG2_avg, hG2_max⟩ :=
    find_nearly_reg_subgraph G₁ A₁ B₁ (2 ^ 17 : ℝ) δ₁ (by norm_num) hδ1_pos hbr1
  have hlam_max : ∀ v ∈ W, (G₂.degree v : ℝ) ≤ (8 * (2 ^ 17 : ℝ)) * ((δ₁ : ℝ) / 2) := fun v hv => by
    have := hG2_max v hv; linarith
  have hreg := regular_subgraph_in_almost_regular_on G₂ W hWne hG2_supp (8 * (2 ^ 17 : ℝ)) ((δ₁ : ℝ) / 2)
    (by norm_num) hG2_avg hlam_max k hk (by
      have hconst : (10 ^ 11 : ℝ) * (4 * (8 * (2 ^ 17 : ℝ))) ^ 3 ≤ (10 ^ 32 : ℝ) / 2 := by norm_num
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith)
  exact hreg.mono (hG2_le.trans hG1_le)

/-! ## Section 3: Key Random Regularization Lemma & Janzer–Sudakov Core (`[JS23]` Sections 4–5) -/

/-- **Random Regularization Lemma (`[JS23]` Lemma 4.1):**
Given a bipartite graph `G` on `(A, B)` (`A, B` nonempty) with `r`-regular `B`, `d_G(u) ≤ 2^t`
for `u ∈ A`, pairwise codegree `≤ 2^(r s - (r - 1) t)` on `A`, and `e(G) ≥ 2^s |A|` (`1 ≤ s < t`),
there exist nonempty `A'' ⊆ A`, `B'' ⊆ B` such that `N_G(v) ⊆ A''` for all `v ∈ B''` and the
induced bipartite subgraph `G' = G[A'' ∪ B'']` has `d' = e(G') / |A''| ≥ 2^(rs - (r-1)t) / (10 (t-s) r)`
and `d_{G'}(u) ≤ 40 (t - s) r^2 d'` for all `u ∈ A''`. -/
lemma random_regularization {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hbip : IsBipartiteOn G A B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (r s t : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (hst : s < t)
    (hdegB : ∀ v ∈ B, G.degree v = r)
    (hdegA : ∀ u ∈ A, G.degree u ≤ 2 ^ t)
    (hcodeg : ∀ u ∈ A, ∀ u' ∈ A, u ≠ u' →
      ((G.neighborFinset u ∩ G.neighborFinset u').card : ℝ) ≤
        (2 : ℝ) ^ ((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ)))
    (hedges : (2 : ℝ) ^ s * (A.card : ℝ) ≤ (G.edgeFinset.card : ℝ)) :
    ∃ (A'' B'' : Finset V),
      A'' ⊆ A ∧ B'' ⊆ B ∧ A''.Nonempty ∧ B''.Nonempty ∧
      (∀ v ∈ B'', G.neighborFinset v ⊆ A'') ∧
      (2 : ℝ) ^ ((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) / (10 * ((t - s : ℕ) : ℝ) * (r : ℝ)) ≤
        ((r : ℝ) * (B''.card : ℝ)) / (A''.card : ℝ) ∧
      ∀ u ∈ A'',
        ((G.neighborFinset u ∩ B'').card : ℝ) ≤
          40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 * (((r : ℝ) * (B''.card : ℝ)) / (A''.card : ℝ)) := by
  classical
  have hts_pos : 0 < t - s := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hts_r_pos : (0 : ℝ) < ((t - s : ℕ) : ℝ) := by exact_mod_cast hts_pos
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hBne
  have hE_eq : G.edgeFinset.card = r * B.card := by
    have h1 := bipartite_sum_degrees_right G hbip
    have h2 : ∑ v ∈ B, G.degree v = B.card * r := by
      rw [Finset.sum_congr rfl (fun v hv => hdegB v hv), Finset.sum_const, smul_eq_mul]
    rw [← h1, h2, mul_comm]
  have hNv_subA : ∀ v ∈ B, G.neighborFinset v ⊆ A := fun v hv u hu => by
    rcases hbip.2 v u ((SimpleGraph.mem_neighborFinset _ _ _).mp hu) with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h (Finset.disjoint_right.mp hbip.1 hv)
    · exact h
  have hNu_subB : ∀ u ∈ A, G.neighborFinset u ⊆ B := fun u hu v hv => by
    rcases hbip.2 u v ((SimpleGraph.mem_neighborFinset _ _ _).mp hv) with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (Finset.disjoint_left.mp hbip.1 hu)
  -- Dyadic bucket `α u ∈ [s + 1, t]` for `u ∈ A`:
  let α : V → ℕ := fun u => if G.degree u ≤ 2 ^ (s + 1) then s + 1 else Nat.clog 2 (G.degree u)
  have hα_range : ∀ u ∈ A, s + 1 ≤ α u ∧ α u ≤ t := by
    intro u hu
    dsimp [α]; split_ifs with hle
    · exact ⟨le_rfl, by omega⟩
    · push Not at hle
      constructor
      · have h1 : s + 1 < Nat.clog 2 (G.degree u) := (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mpr hle
        omega
      · exact (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (hdegA u hu)
  have hdeg_le_pow : ∀ u ∈ A, G.degree u ≤ 2 ^ (α u) := by
    intro u _
    dsimp [α]; split_ifs with hle
    · exact hle
    · exact Nat.le_pow_clog (by omega : 1 < 2) (G.degree u)
  have hpow_le_deg : ∀ u ∈ A, 2 ^ (α u) ≤ 2 ^ (s + 1) + 2 * G.degree u := by
    intro u _
    dsimp [α]; split_ifs with hle
    · omega
    · push Not at hle
      have hclog_pos : 0 < Nat.clog 2 (G.degree u) := by
        have := (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mpr hle; omega
      have hprev : 2 ^ (Nat.clog 2 (G.degree u) - 1) < G.degree u :=
        Nat.pow_pred_clog_lt_self (by omega : 1 < 2) (by
          have : 1 < 2 ^ (s + 1) := Nat.one_lt_pow (by omega) (by omega)
          omega)
      have hpow_eq : 2 ^ (Nat.clog 2 (G.degree u)) = 2 * 2 ^ (Nat.clog 2 (G.degree u) - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hclog_pos, pow_succ, mul_comm]
      rw [hpow_eq]
      calc 2 * 2 ^ (Nat.clog 2 (G.degree u) - 1) ≤ 2 * G.degree u := Nat.mul_le_mul_left 2 (le_of_lt hprev)
        _ ≤ 2 ^ (s + 1) + 2 * G.degree u := Nat.le_add_left _ _
  -- Sum of buckets `β v = ∑ u ∈ N(v), α u ∈ [r (s + 1), r t]` for `v ∈ B`:
  let β : V → ℕ := fun v => ∑ u ∈ G.neighborFinset v, α u
  have hβ_range : ∀ v ∈ B, v ∈ B → r * (s + 1) ≤ β v ∧ β v ≤ r * t := by
    intro v hv _
    have hcard : (G.neighborFinset v).card = r := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdegB v hv]
    constructor
    · calc r * (s + 1) = ∑ _u ∈ G.neighborFinset v, (s + 1) := by rw [Finset.sum_const, smul_eq_mul, hcard]
        _ ≤ ∑ u ∈ G.neighborFinset v, α u := Finset.sum_le_sum (fun u hu => (hα_range u (hNv_subA v hv hu)).1)
    · calc ∑ u ∈ G.neighborFinset v, α u
          ≤ ∑ _u ∈ G.neighborFinset v, t := Finset.sum_le_sum (fun u hu => (hα_range u (hNv_subA v hv hu)).2)
        _ = r * t := by rw [Finset.sum_const, smul_eq_mul, hcard]
  -- Pigeonhole over `I := Finset.Icc (r * (s + 1)) (r * t)` (`|I| ≤ (t - s) * r`):
  let I : Finset ℕ := Finset.Icc (r * (s + 1)) (r * t)
  have hI_card : I.card ≤ (t - s) * r := by
    rw [Nat.card_Icc]
    have h1 : r * (s + 1) ≤ r * t := Nat.mul_le_mul_left r (by omega)
    have h2 : r * t + 1 - r * (s + 1) = r * (t - s - 1) + 1 := by
      have : r * t = r * (s + 1) + r * (t - s - 1) := by
        rw [← mul_add]; congr 1; omega
      omega
    have h3 : r * (t - s - 1) + r = (t - s) * r := by
      rw [mul_comm (t - s) r, ← mul_add_one]; congr 1; omega
    omega
  have hex_γ : ∃ γ ∈ I, B.card ≤ (t - s) * r * (B.filter (fun v => β v = γ)).card := by
    by_contra hall; push Not at hall
    have hsum : B.card = ∑ γ ∈ I, (B.filter (fun v => β v = γ)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := β) (t := I) (fun v hv => by
        dsimp [I]; rw [Finset.mem_coe, Finset.mem_Icc]; exact hβ_range v (Finset.mem_coe.mp hv) (Finset.mem_coe.mp hv))]
    have hlt : (t - s) * r * B.card < I.card * B.card := by
      calc (t - s) * r * B.card
          = ∑ γ ∈ I, (t - s) * r * (B.filter (fun v => β v = γ)).card := by rw [hsum, Finset.mul_sum]
        _ < ∑ _γ ∈ I, B.card := by
            have hIne : I.Nonempty := ⟨r * (s + 1), Finset.mem_Icc.mpr ⟨le_rfl, Nat.mul_le_mul_left r (by omega)⟩⟩
            exact Finset.sum_lt_sum_of_nonempty hIne (fun γ hγ => hall γ hγ)
        _ = I.card * B.card := by rw [Finset.sum_const, smul_eq_mul]
    have hle : I.card * B.card ≤ (t - s) * r * B.card := Nat.mul_le_mul_right B.card hI_card
    omega
  obtain ⟨γ, hγI, hBt_card⟩ := hex_γ
  have hγ_lo : r * (s + 1) ≤ γ := (Finset.mem_Icc.mp hγI).1
  have hγ_hi : γ ≤ r * t := (Finset.mem_Icc.mp hγI).2
  let B_t : Finset V := B.filter (fun v => β v = γ)
  have hBt_sub : B_t ⊆ B := Finset.filter_subset _ _
  -- Bernoulli distribution on `A` with `p u = 2 ^ ((α u : ℤ) - (t : ℤ))`:
  let p : V → ℝ := fun u => if u ∈ A then (2 : ℝ) ^ ((α u : ℤ) - (t : ℤ)) else 0
  have hp : ∀ u, 0 ≤ p u ∧ p u ≤ 1 := by
    intro u; dsimp [p]; split_ifs with hu
    · constructor
      · positivity
      · have hle : (α u : ℤ) - (t : ℤ) ≤ 0 := by have := (hα_range u hu).2; omega
        exact zpow_le_one_of_nonpos₀ (by norm_num) hle
    · exact ⟨le_rfl, zero_le_one⟩
  -- For any `v ∈ B_t`, `∏ u ∈ N(v), p u = 2 ^ (γ - r t)`:
  have hprod_Bt : ∀ v ∈ B_t, ∏ u ∈ G.neighborFinset v, p u = (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) := by
    intro v hv
    have hvB : v ∈ B := hBt_sub hv
    have hβv : β v = γ := (Finset.mem_filter.mp hv).2
    have hcard : (G.neighborFinset v).card = r := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdegB v hvB]
    have h1 : ∏ u ∈ G.neighborFinset v, p u =
        ∏ u ∈ G.neighborFinset v, (2 : ℝ) ^ ((α u : ℤ) - (t : ℤ)) :=
      Finset.prod_congr rfl (fun u hu => by dsimp [p]; simp only [hNv_subA v hvB hu, ↓reduceIte])
    rw [h1, ← zpow_sum_two]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    have hsum_α : ∑ u ∈ G.neighborFinset v, (α u : ℤ) = (γ : ℤ) := by
      have : (∑ u ∈ G.neighborFinset v, α u) = γ := hβv
      exact_mod_cast this
    rw [hsum_α]
  -- Threshold `θ := 4 * r * 2^(γ - (r - 1) t)`:
  let θ : ℝ := 4 * (r : ℝ) * (2 : ℝ) ^ ((γ : ℤ) - ((r : ℤ) - 1) * (t : ℤ))
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  -- For `S : Finset V`, define `B'(S) := B_t.filter (fun v => G.neighborFinset v ⊆ S)`:
  let B' (S : Finset V) : Finset V := B_t.filter (fun v => G.neighborFinset v ⊆ S)
  -- **Key Claim:** for any `v ∈ B_t` and `u ∈ G.neighborFinset v`,
  -- `∑_{S : N(v) ⊆ S} bernWt p S * 1_{θ ≤ |N(u) ∩ B'(S)|} ≤ 2^(γ - r t) / (2 * r)`!
  have hclaim : ∀ v ∈ B_t, ∀ u ∈ G.neighborFinset v,
      ∑ S : Finset V, bernWt p S *
        (if G.neighborFinset v ⊆ S ∧ θ ≤ ((G.neighborFinset u ∩ B' S).card : ℝ) then (1 : ℝ) else 0) ≤
        (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) / (2 * (r : ℝ)) := by
    intro v hv u hu
    have hvB : v ∈ B := hBt_sub hv
    have huA : u ∈ A := hNv_subA v hvB hu
    -- Markov: `1_{N(v) ⊆ S ∧ θ ≤ |N(u) ∩ B'(S)|} ≤ θ⁻¹ * 1_{N(v) ⊆ S} * |N(u) ∩ B'(S)|`:
    have hmark :
        ∑ S : Finset V, bernWt p S *
          (if G.neighborFinset v ⊆ S ∧ θ ≤ ((G.neighborFinset u ∩ B' S).card : ℝ) then (1 : ℝ) else 0) ≤
        θ⁻¹ * ∑ S : Finset V, bernWt p S *
          (if G.neighborFinset v ⊆ S then ((G.neighborFinset u ∩ B' S).card : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun S _ => ?_)
      have hwt := bernWt_nonneg hp S
      by_cases hNv : G.neighborFinset v ⊆ S
      · by_cases hge : θ ≤ ((G.neighborFinset u ∩ B' S).card : ℝ)
        · simp only [hNv, hge, and_self, ite_true, mul_one]
          have h1 : 1 ≤ θ⁻¹ * ((G.neighborFinset u ∩ B' S).card : ℝ) := by
            rw [inv_mul_eq_div, one_le_div hθ_pos]; exact hge
          nlinarith
        · simp only [hNv, hge, and_false, ite_false, ite_true, mul_zero]
          exact mul_nonneg (inv_nonneg.mpr (le_of_lt hθ_pos)) (mul_nonneg hwt (Nat.cast_nonneg _))
      · simp [hNv]
    -- Expand `∑ S, bernWt p S * (if N(v) ⊆ S then |N(u) ∩ B'(S)| else 0) = ∑ w ∈ N(u) ∩ B_t, ∏ z ∈ N(v) ∪ N(w), p z`:
    have hexp_eq :
        ∑ S : Finset V, bernWt p S *
          (if G.neighborFinset v ⊆ S then ((G.neighborFinset u ∩ B' S).card : ℝ) else 0) =
        ∑ w ∈ G.neighborFinset u ∩ B_t, ∏ z ∈ G.neighborFinset v ∪ G.neighborFinset w, p z := by
      have hinner : ∀ S : Finset V,
          (if G.neighborFinset v ⊆ S then ((G.neighborFinset u ∩ B' S).card : ℝ) else 0) =
          ∑ w ∈ G.neighborFinset u ∩ B_t,
            if G.neighborFinset v ∪ G.neighborFinset w ⊆ S then (1 : ℝ) else 0 := by
        intro S
        by_cases hNv : G.neighborFinset v ⊆ S
        · simp only [hNv, ↓reduceIte]
          have hcard : ((G.neighborFinset u ∩ B' S).card : ℝ) =
              ∑ w ∈ G.neighborFinset u ∩ B_t, if G.neighborFinset w ⊆ S then (1 : ℝ) else 0 := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext w; simp [B', and_assoc]
          rw [hcard]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          simp [Finset.union_subset_iff, hNv]
        · simp only [hNv, ↓reduceIte]; symm
          refine Finset.sum_eq_zero (fun w _ => ?_)
          split_ifs with hsub
          · exact absurd (Finset.subset_union_left.trans hsub) hNv
          · rfl
      simp_rw [hinner, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      have h1 := sum_bernWt_subset p (G.neighborFinset v ∪ G.neighborFinset w)
      have h2 : ∑ S : Finset V, bernWt p S * (if G.neighborFinset v ∪ G.neighborFinset w ⊆ S then (1 : ℝ) else 0) =
          ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => G.neighborFinset v ∪ G.neighborFinset w ⊆ S), bernWt p S := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
      rw [h2, h1]
    -- Split `G.neighborFinset u ∩ B_t` into `W₁` (`N(w) ∩ N(v) = {u}`) and `W₂` (`N(w) ∩ N(v) ≠ {u}`):
    let W := G.neighborFinset u ∩ B_t
    let W₁ := W.filter (fun w => G.neighborFinset w ∩ G.neighborFinset v = {u})
    let W₂ := W.filter (fun w => G.neighborFinset w ∩ G.neighborFinset v ≠ {u})
    have hsplitW : ∑ w ∈ W, ∏ z ∈ G.neighborFinset v ∪ G.neighborFinset w, p z =
        (∑ w ∈ W₁, ∏ z ∈ G.neighborFinset v ∪ G.neighborFinset w, p z) +
        (∑ w ∈ W₂, ∏ z ∈ G.neighborFinset v ∪ G.neighborFinset w, p z) := by
      rw [← Finset.sum_filter_add_sum_filter_not W (fun w => G.neighborFinset w ∩ G.neighborFinset v = {u})]
    -- Bound Sum 1 (`W₁`): each term equals `2^(γ - r t) * 2^(γ - α u - (r - 1) t)`, and `|W₁| ≤ d_G(u) ≤ 2^(α u)`!
    have hsum1 : ∑ w ∈ W₁, ∏ z ∈ G.neighborFinset v ∪ G.neighborFinset w, p z ≤
        (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) * (2 : ℝ) ^ ((γ : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) := by
      have hterm1 : ∀ w ∈ W₁, ∏ z ∈ G.neighborFinset v ∪ G.neighborFinset w, p z =
          (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) *
          (2 : ℝ) ^ ((γ : ℤ) - (α u : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) := by
        intro w hw
        have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
        have hwBt : w ∈ B_t := (Finset.mem_inter.mp hwW).2
        have hw_u : u ∈ G.neighborFinset w :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (G.symm.symm _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hwW).1))
        have hinter : G.neighborFinset w ∩ G.neighborFinset v = {u} := (Finset.mem_filter.mp hw).2
        have hunion : G.neighborFinset v ∪ G.neighborFinset w = G.neighborFinset v ∪ (G.neighborFinset w).erase u := by
          ext z; simp only [Finset.mem_union, Finset.mem_erase]
          constructor
          · rintro (hzv | hzw)
            · exact Or.inl hzv
            · by_cases hzu : z = u
              · subst hzu; exact Or.inl hu
              · exact Or.inr ⟨hzu, hzw⟩
          · rintro (hzv | ⟨_, hzw⟩)
            · exact Or.inl hzv
            · exact Or.inr hzw
        have hdisj_vw : Disjoint (G.neighborFinset v) ((G.neighborFinset w).erase u) := by
          rw [Finset.disjoint_left]
          intro z hzv hzw
          have hmem : z ∈ G.neighborFinset w ∩ G.neighborFinset v :=
            Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hzw).2, hzv⟩
          rw [hinter, Finset.mem_singleton] at hmem
          exact (Finset.mem_erase.mp hzw).1 hmem
        rw [hunion, Finset.prod_union hdisj_vw, hprod_Bt v hv]
        congr 1
        have hpw : (∏ z ∈ (G.neighborFinset w).erase u, p z) * p u = (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) := by
          rw [mul_comm, Finset.mul_prod_erase _ _ hw_u, hprod_Bt w hwBt]
        have hpu_eq : p u = (2 : ℝ) ^ ((α u : ℤ) - (t : ℤ)) := by dsimp [p]; simp only [huA, ↓reduceIte]
        have hpu_ne : p u ≠ 0 := by rw [hpu_eq]; positivity
        apply mul_right_cancel₀ hpu_ne
        rw [hpw, hpu_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; ring
      rw [Finset.sum_congr rfl hterm1, Finset.sum_const, nsmul_eq_mul]
      have hW1_le : (W₁.card : ℝ) ≤ (2 : ℝ) ^ (α u : ℤ) := by
        have h1 : W₁.card ≤ G.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
        have h2 : W₁.card ≤ 2 ^ (α u) := h1.trans (hdeg_le_pow u huA)
        rw [zpow_natCast]; exact_mod_cast h2
      have hmul := mul_le_mul_of_nonneg_right hW1_le (show 0 ≤ (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) *
          (2 : ℝ) ^ ((γ : ℤ) - (α u : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) by positivity)
      have hrhs : (2 : ℝ) ^ (α u : ℤ) * ((2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) *
          (2 : ℝ) ^ ((γ : ℤ) - (α u : ℤ) - ((r : ℤ) - 1) * (t : ℤ))) =
          (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) * (2 : ℝ) ^ ((γ : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) := by
        rw [mul_left_comm, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 2; ring
      linarith
    -- Bound Sum 2 (`W₂`): each term `≤ 2^(γ - r t)`, and `|W₂| ≤ r * 2^(rs - (r-1)t) ≤ 2^(γ - (r-1)t)`!
    have hsum2 : ∑ w ∈ W₂, ∏ z ∈ G.neighborFinset v ∪ G.neighborFinset w, p z ≤
        (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) * (2 : ℝ) ^ ((γ : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) := by
      have hterm2 : ∀ w ∈ W₂, ∏ z ∈ G.neighborFinset v ∪ G.neighborFinset w, p z ≤
          (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) := by
        intro w _
        have hunion : G.neighborFinset v ∪ G.neighborFinset w =
            G.neighborFinset v ∪ (G.neighborFinset w \ G.neighborFinset v) :=
          (Finset.union_sdiff_self_eq_union).symm
        rw [hunion, Finset.prod_union Finset.disjoint_sdiff, hprod_Bt v hv]
        have hle1 : ∏ z ∈ G.neighborFinset w \ G.neighborFinset v, p z ≤ 1 := by
          have hgen : ∀ s : Finset V, ∏ z ∈ s, p z ≤ 1 := fun s => by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha]
              calc p a * ∏ z ∈ s, p z ≤ 1 * 1 := mul_le_mul (hp a).2 ih (Finset.prod_nonneg (fun z _ => (hp z).1)) zero_le_one
                _ = 1 := one_mul 1
          exact hgen _
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) := by positivity
        nlinarith
      have hW2_sub : W₂ ⊆ ((G.neighborFinset v).erase u).biUnion (fun u' => G.neighborFinset u ∩ G.neighborFinset u') := by
        intro w hw
        have hwW : w ∈ W := (Finset.mem_filter.mp hw).1
        have hwu : w ∈ G.neighborFinset u := (Finset.mem_inter.mp hwW).1
        have hne_sing : G.neighborFinset w ∩ G.neighborFinset v ≠ {u} := (Finset.mem_filter.mp hw).2
        have hu_mem : u ∈ G.neighborFinset w ∩ G.neighborFinset v :=
          Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (G.symm.symm _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp hwu)), hu⟩
        have hex_u' : ∃ u' ∈ G.neighborFinset w ∩ G.neighborFinset v, u' ≠ u := by
          by_contra hall; push Not at hall
          apply hne_sing; ext z; simp only [Finset.mem_singleton]
          exact ⟨fun hz => hall z hz, fun h => h ▸ hu_mem⟩
        obtain ⟨u', hu'mem, hu'ne⟩ := hex_u'
        refine Finset.mem_biUnion.mpr ⟨u', Finset.mem_erase.mpr ⟨hu'ne, (Finset.mem_inter.mp hu'mem).2⟩,
          Finset.mem_inter.mpr ⟨hwu, (SimpleGraph.mem_neighborFinset _ _ _).mpr (G.symm.symm _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hu'mem).1))⟩⟩
      have hW2_card : (W₂.card : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ ((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) := by
        have h1 : W₂.card ≤ ∑ u' ∈ (G.neighborFinset v).erase u, (G.neighborFinset u ∩ G.neighborFinset u').card :=
          (Finset.card_le_card hW2_sub).trans Finset.card_biUnion_le
        have h1_r : (W₂.card : ℝ) ≤ ∑ u' ∈ (G.neighborFinset v).erase u, ((G.neighborFinset u ∩ G.neighborFinset u').card : ℝ) := by
          exact_mod_cast h1
        have h2 : ∑ u' ∈ (G.neighborFinset v).erase u, ((G.neighborFinset u ∩ G.neighborFinset u').card : ℝ) ≤
            ∑ _u' ∈ (G.neighborFinset v).erase u, (2 : ℝ) ^ ((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) :=
          Finset.sum_le_sum (fun u' hu' => hcodeg u huA u' (hNv_subA v hvB (Finset.mem_erase.mp hu').2) (Ne.symm (Finset.mem_erase.mp hu').1))
        rw [Finset.sum_const, nsmul_eq_mul] at h2
        have hcard_le : (((G.neighborFinset v).erase u).card : ℝ) ≤ (r : ℝ) := by
          have : ((G.neighborFinset v).erase u).card ≤ (G.neighborFinset v).card := Finset.card_le_card (Finset.erase_subset _ _)
          rw [SimpleGraph.card_neighborFinset_eq_degree, hdegB v hvB] at this
          exact_mod_cast this
        have h3 := mul_le_mul_of_nonneg_right hcard_le (show (0 : ℝ) ≤ (2 : ℝ) ^ ((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) by positivity)
        linarith
      have hr_le_2r : (r : ℝ) ≤ (2 : ℝ) ^ (r : ℤ) := by
        rw [zpow_natCast]
        have : r ≤ 2 ^ r := Nat.le_of_lt (Nat.lt_two_pow_self)
        exact_mod_cast this
      have hW2_le : (W₂.card : ℝ) ≤ (2 : ℝ) ^ ((γ : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) := by
        calc (W₂.card : ℝ)
            ≤ (2 : ℝ) ^ (r : ℤ) * (2 : ℝ) ^ ((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) :=
              hW2_card.trans (mul_le_mul_of_nonneg_right hr_le_2r (by positivity))
          _ = (2 : ℝ) ^ ((r : ℤ) * ((s : ℤ) + 1) - ((r : ℤ) - 1) * (t : ℤ)) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ ((γ : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) :=
              zpow_le_zpow_right₀ (by norm_num) (by
                have hγz : (r : ℤ) * ((s : ℤ) + 1) ≤ (γ : ℤ) := by exact_mod_cast hγ_lo
                linarith)
      calc ∑ w ∈ W₂, ∏ z ∈ G.neighborFinset v ∪ G.neighborFinset w, p z
          ≤ ∑ _w ∈ W₂, (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) := Finset.sum_le_sum hterm2
        _ = (W₂.card : ℝ) * (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ ((γ : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) * (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) :=
            mul_le_mul_of_nonneg_right hW2_le (by positivity)
        _ = _ := mul_comm _ _
    -- Combine Markov + `hsum1` + `hsum2`:
    have htot : ∑ S : Finset V, bernWt p S *
        (if G.neighborFinset v ⊆ S then ((G.neighborFinset u ∩ B' S).card : ℝ) else 0) ≤
        2 * ((2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) * (2 : ℝ) ^ ((γ : ℤ) - ((r : ℤ) - 1) * (t : ℤ))) := by
      rw [hexp_eq, hsplitW]; linarith
    have hdiv : θ⁻¹ * (2 * ((2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) *
        (2 : ℝ) ^ ((γ : ℤ) - ((r : ℤ) - 1) * (t : ℤ)))) =
        (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) / (2 * (r : ℝ)) := by
      dsimp [θ]
      have hne : (2 : ℝ) ^ ((γ : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) ≠ 0 := by positivity
      field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr (le_of_lt hθ_pos))
    linarith
  -- Now define `X(S) = r * |B'(S)|`, `Y(S) = ∑ v ∈ B_t, ∑ u ∈ N(v), 1_{N(v) ⊆ S ∧ θ ≤ |N(u) ∩ B'(S)|}`:
  let X (S : Finset V) : ℝ := (r : ℝ) * ((B' S).card : ℝ)
  let Y (S : Finset V) : ℝ := ∑ v ∈ B_t, ∑ u ∈ G.neighborFinset v,
    if G.neighborFinset v ⊆ S ∧ θ ≤ ((G.neighborFinset u ∩ B' S).card : ℝ) then (1 : ℝ) else 0
  have hEX : ∑ S : Finset V, bernWt p S * X S =
      (r : ℝ) * (B_t.card : ℝ) * (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) := by
    have hcard : ∀ S : Finset V, X S = (r : ℝ) * ∑ v ∈ B_t, if G.neighborFinset v ⊆ S then (1 : ℝ) else 0 := by
      intro S; dsimp [X, B']
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hcard, ← mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ v ∈ B_t, ∑ S : Finset V, bernWt p S * (r : ℝ) * (if G.neighborFinset v ⊆ S then (1 : ℝ) else 0) =
        (r : ℝ) * (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) := by
      intro v hv
      have h1 : ∀ S : Finset V, bernWt p S * (r : ℝ) * (if G.neighborFinset v ⊆ S then (1 : ℝ) else 0) =
          (r : ℝ) * (bernWt p S * (if G.neighborFinset v ⊆ S then (1 : ℝ) else 0)) := fun S => by ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      have h2 : ∑ S : Finset V, bernWt p S * (if G.neighborFinset v ⊆ S then (1 : ℝ) else 0) =
          ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => G.neighborFinset v ⊆ S), bernWt p S := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
      rw [h2, sum_bernWt_subset, hprod_Bt v hv]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
  have hEY : (r : ℝ) * (∑ S : Finset V, bernWt p S * Y S) ≤
      (r : ℝ) * (B_t.card : ℝ) * (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) / 2 := by
    have hY_eq : ∑ S : Finset V, bernWt p S * Y S =
        ∑ v ∈ B_t, ∑ S : Finset V, ∑ u ∈ G.neighborFinset v,
          bernWt p S * (if G.neighborFinset v ⊆ S ∧ θ ≤ ((G.neighborFinset u ∩ B' S).card : ℝ) then (1 : ℝ) else 0) := by
      simp_rw [Y, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hY_eq]
    have hper_v : ∀ v ∈ B_t,
        ∑ S : Finset V, ∑ u ∈ G.neighborFinset v,
          bernWt p S * (if G.neighborFinset v ⊆ S ∧ θ ≤ ((G.neighborFinset u ∩ B' S).card : ℝ) then (1 : ℝ) else 0) ≤
        (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) / 2 := by
      intro v hv
      rw [Finset.sum_comm]
      calc _ ≤ ∑ _u ∈ G.neighborFinset v, ((2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) / (2 * (r : ℝ))) :=
            Finset.sum_le_sum (fun u hu => hclaim v hv u hu)
        _ = (r : ℝ) * ((2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) / (2 * (r : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, hdegB v (hBt_sub hv)]
        _ = (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) / 2 := by field_simp
    have hsum_le : ∑ v ∈ B_t, ∑ S : Finset V, ∑ u ∈ G.neighborFinset v,
        bernWt p S * (if G.neighborFinset v ⊆ S ∧ θ ≤ ((G.neighborFinset u ∩ B' S).card : ℝ) then (1 : ℝ) else 0) ≤
        (B_t.card : ℝ) * ((2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) / 2) := by
      calc _ ≤ ∑ _v ∈ B_t, ((2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) / 2) := Finset.sum_le_sum hper_v
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hr_pos)
    have hrhs : (r : ℝ) * ((B_t.card : ℝ) * ((2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) / 2)) =
        (r : ℝ) * (B_t.card : ℝ) * (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) / 2 := by ring
    linarith
  -- Compute `E[|S ∩ A|] ≤ 4 * 2^(-t) * e(G)`:
  have hEA' : ∑ S : Finset V, bernWt p S * ((S ∩ A).card : ℝ) ≤
      4 * (2 : ℝ) ^ (-(t : ℤ)) * (G.edgeFinset.card : ℝ) := by
    rw [sum_bernWt_card_inter p A]
    have h1 : ∑ u ∈ A, p u = (2 : ℝ) ^ (-(t : ℤ)) * ∑ u ∈ A, (2 : ℝ) ^ (α u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      dsimp [p]; simp only [hu, ↓reduceIte]; rw [← zpow_natCast (2 : ℝ) (α u), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring
    rw [h1]
    have h2 : ∑ u ∈ A, (2 : ℝ) ^ (α u) ≤ 4 * (G.edgeFinset.card : ℝ) := by
      have h3 : ∑ u ∈ A, (2 : ℝ) ^ (α u) ≤ ∑ u ∈ A, ((2 : ℝ) ^ (s + 1) + 2 * (G.degree u : ℝ)) :=
        Finset.sum_le_sum (fun u hu => by exact_mod_cast hpow_le_deg u hu)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h3
      have hsumA : (∑ u ∈ A, (G.degree u : ℝ)) = (G.edgeFinset.card : ℝ) := by
        exact_mod_cast bipartite_sum_degrees_left G hbip
      rw [hsumA, pow_succ] at h3
      linarith
    have hmul := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (2 : ℝ) ^ (-(t : ℤ)) by positivity)
    linarith
  -- Combine into `E[X - r Y - |S ∩ A| * c] > 0` where `c := 2^(γ - (r - 1) t) / (10 (t - s) r)`!
  let c : ℝ := (2 : ℝ) ^ ((γ : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) / (10 * ((t - s : ℕ) : ℝ) * (r : ℝ))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hE_pos : 0 < ∑ S : Finset V, bernWt p S * (X S - (r : ℝ) * Y S - ((S ∩ A).card : ℝ) * c) := by
    have hrew : ∀ S : Finset V,
        bernWt p S * (X S - (r : ℝ) * Y S - ((S ∩ A).card : ℝ) * c) =
        bernWt p S * X S - (r : ℝ) * (bernWt p S * Y S) - c * (bernWt p S * ((S ∩ A).card : ℝ)) := fun S => by ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hBt_ge : (G.edgeFinset.card : ℝ) / (((t - s : ℕ) : ℝ) * (r : ℝ)) ≤ (r : ℝ) * (B_t.card : ℝ) := by
      have h1 : (B.card : ℝ) ≤ ((t - s : ℕ) : ℝ) * (r : ℝ) * (B_t.card : ℝ) := by exact_mod_cast hBt_card
      have hE_r : (G.edgeFinset.card : ℝ) = (r : ℝ) * (B.card : ℝ) := by exact_mod_cast hE_eq
      rw [div_le_iff₀ (by positivity), hE_r]
      nlinarith
    have hXY_ge : (G.edgeFinset.card : ℝ) / (2 * ((t - s : ℕ) : ℝ) * (r : ℝ)) *
        (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) ≤
        (∑ S : Finset V, bernWt p S * X S) - (r : ℝ) * (∑ S : Finset V, bernWt p S * Y S) := by
      have h1 : (r : ℝ) * (B_t.card : ℝ) * (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) / 2 ≤
          (∑ S : Finset V, bernWt p S * X S) - (r : ℝ) * (∑ S : Finset V, bernWt p S * Y S) := by linarith
      have h2 := mul_le_mul_of_nonneg_right hBt_ge (show (0 : ℝ) ≤ (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) / 2 by positivity)
      have hlhs : (G.edgeFinset.card : ℝ) / (((t - s : ℕ) : ℝ) * (r : ℝ)) *
          ((2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) / 2) =
          (G.edgeFinset.card : ℝ) / (2 * ((t - s : ℕ) : ℝ) * (r : ℝ)) *
          (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) := by ring
      have hrhs : (r : ℝ) * (B_t.card : ℝ) * ((2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) / 2) =
          (r : ℝ) * (B_t.card : ℝ) * (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) / 2 := by ring
      linarith
    have hAc_le : c * (∑ S : Finset V, bernWt p S * ((S ∩ A).card : ℝ)) ≤
        (4 / 10 : ℝ) * ((G.edgeFinset.card : ℝ) / (((t - s : ℕ) : ℝ) * (r : ℝ)) *
          (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ))) := by
      have h1 := mul_le_mul_of_nonneg_left hEA' (le_of_lt hc_pos)
      have heq : c * (4 * (2 : ℝ) ^ (-(t : ℤ)) * (G.edgeFinset.card : ℝ)) =
          (4 / 10 : ℝ) * ((G.edgeFinset.card : ℝ) / (((t - s : ℕ) : ℝ) * (r : ℝ)) *
            (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ))) := by
        dsimp [c]
        have hpow : (2 : ℝ) ^ ((γ : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) * (2 : ℝ) ^ (-(t : ℤ)) =
            (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
        have : (2 : ℝ) ^ ((γ : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) / (10 * ((t - s : ℕ) : ℝ) * (r : ℝ)) *
            (4 * (2 : ℝ) ^ (-(t : ℤ)) * (G.edgeFinset.card : ℝ)) =
            (4 / 10 : ℝ) * ((G.edgeFinset.card : ℝ) / (((t - s : ℕ) : ℝ) * (r : ℝ)) *
              ((2 : ℝ) ^ ((γ : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) * (2 : ℝ) ^ (-(t : ℤ)))) := by ring
        rw [this, hpow]
      linarith
    have hE_pos_r : 0 < (G.edgeFinset.card : ℝ) := by
      have h1 : 0 < (2 : ℝ) ^ s * (A.card : ℝ) := by positivity
      linarith
    have hgap_pos : 0 < (G.edgeFinset.card : ℝ) / (((t - s : ℕ) : ℝ) * (r : ℝ)) *
        (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) := by positivity
    have hrew2 : (G.edgeFinset.card : ℝ) / (2 * ((t - s : ℕ) : ℝ) * (r : ℝ)) *
        (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ)) =
        (1 / 2 : ℝ) * ((G.edgeFinset.card : ℝ) / (((t - s : ℕ) : ℝ) * (r : ℝ)) *
          (2 : ℝ) ^ ((γ : ℤ) - (r : ℤ) * (t : ℤ))) := by ring
    linarith
  have hex_S : ∃ S : Finset V, 0 < X S - (r : ℝ) * Y S - ((S ∩ A).card : ℝ) * c := by
    by_contra hall; push Not at hall
    have hle : ∑ S : Finset V, bernWt p S * (X S - (r : ℝ) * Y S - ((S ∩ A).card : ℝ) * c) ≤ 0 :=
      Finset.sum_nonpos (fun S _ => mul_nonpos_of_nonneg_of_nonpos (bernWt_nonneg hp S) (hall S))
    linarith
  obtain ⟨S, hSgood⟩ := hex_S
  let A' : Finset V := S ∩ A
  let A'' : Finset V := A'.filter (fun u => ((G.neighborFinset u ∩ B' S).card : ℝ) < θ)
  let B'' : Finset V := (B' S).filter (fun v => G.neighborFinset v ⊆ A'')
  -- Show `X S - r * Y S ≤ r * |B''|` (every `v ∈ B'(S) \ B''` has a neighbor `u ∈ A' \ A''`, contributing `≥ 1` to `Y S`)!
  have hXY_le : X S - (r : ℝ) * Y S ≤ (r : ℝ) * (B''.card : ℝ) := by
    have hbad_le : (((B' S) \ B'').card : ℝ) ≤ Y S := by
      have hcard : (((B' S) \ B'').card : ℝ) = ∑ v ∈ B_t, if v ∈ (B' S) \ B'' then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        apply congrArg (Nat.cast (R := ℝ)); apply congrArg Finset.card
        ext v; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1, h⟩, fun h => h.2⟩
      rw [hcard]
      refine Finset.sum_le_sum (fun v hv => ?_)
      by_cases hbad : v ∈ (B' S) \ B''
      · simp only [hbad, ↓reduceIte]
        have hvB' : v ∈ B' S := (Finset.mem_sdiff.mp hbad).1
        have hvnot : v ∉ B'' := (Finset.mem_sdiff.mp hbad).2
        have hNvS : G.neighborFinset v ⊆ S := (Finset.mem_filter.mp hvB').2
        have hex_u : ∃ u ∈ G.neighborFinset v, θ ≤ ((G.neighborFinset u ∩ B' S).card : ℝ) := by
          by_contra hall; push Not at hall
          apply hvnot; refine Finset.mem_filter.mpr ⟨hvB', fun u hu => ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hNvS hu, hNv_subA v (hBt_sub hv) hu⟩, hall u hu⟩
        obtain ⟨u₀, hu0, hge0⟩ := hex_u
        calc (1 : ℝ) = if G.neighborFinset v ⊆ S ∧ θ ≤ ((G.neighborFinset u₀ ∩ B' S).card : ℝ) then 1 else 0 := by
              simp only [hNvS, hge0, and_self, ↓reduceIte]
          _ ≤ ∑ u ∈ G.neighborFinset v,
                if G.neighborFinset v ⊆ S ∧ θ ≤ ((G.neighborFinset u ∩ B' S).card : ℝ) then (1 : ℝ) else 0 :=
              Finset.single_le_sum (f := fun u => if G.neighborFinset v ⊆ S ∧ θ ≤ ((G.neighborFinset u ∩ B' S).card : ℝ) then (1 : ℝ) else 0) (fun u _ => by split_ifs <;> norm_num) hu0
      · simp only [hbad, ↓reduceIte]
        exact Finset.sum_nonneg (fun u _ => by split_ifs <;> norm_num)
    have hdiff : ((B' S).card : ℝ) - (B''.card : ℝ) = (((B' S) \ B'').card : ℝ) := by
      have hsub : B'' ⊆ B' S := Finset.filter_subset _ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      have : (((B' S) \ B'').card : ℝ) + (B''.card : ℝ) = ((B' S).card : ℝ) := by exact_mod_cast this
      linarith
    dsimp [X]; nlinarith
  have hB''_pos : 0 < (r : ℝ) * (B''.card : ℝ) := by
    have : 0 ≤ ((S ∩ A).card : ℝ) * c := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hc_pos)
    linarith
  have hB''_ne : B''.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (B''.card : ℝ) := by nlinarith
    exact_mod_cast this)
  have hA''_ne : A''.Nonempty := by
    obtain ⟨v₀, hv0⟩ := hB''_ne
    have hv0B : v₀ ∈ B := hBt_sub (Finset.filter_subset _ _ (Finset.filter_subset _ _ hv0))
    have hpos : 0 < (G.neighborFinset v₀).card := by rw [SimpleGraph.card_neighborFinset_eq_degree, hdegB v₀ hv0B]; omega
    obtain ⟨u₀, hu0⟩ := Finset.card_pos.mp hpos
    exact ⟨u₀, (Finset.mem_filter.mp hv0).2 hu0⟩
  have hA''_pos : (0 : ℝ) < (A''.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA''_ne
  have hA''_le_A' : (A''.card : ℝ) ≤ (A'.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hd'_ge_c : c ≤ ((r : ℝ) * (B''.card : ℝ)) / (A''.card : ℝ) := by
    rw [le_div_iff₀ hA''_pos]
    have h1 : (A'.card : ℝ) * c < (r : ℝ) * (B''.card : ℝ) := by linarith
    have h2 : (A''.card : ℝ) * c ≤ (A'.card : ℝ) * c := mul_le_mul_of_nonneg_right hA''_le_A' (le_of_lt hc_pos)
    linarith
  refine ⟨A'', B'', (Finset.filter_subset _ _).trans Finset.inter_subset_right,
    (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hBt_sub),
    hA''_ne, hB''_ne, fun v hv => (Finset.mem_filter.mp hv).2, ?_, ?_⟩
  · -- Lower bound on `d'`: `c ≥ 2^(rs - (r-1)t) / (10 (t - s) r)` since `γ ≥ r (s + 1) ≥ r s`!
    have hpow_ge : (2 : ℝ) ^ ((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) ≤
        (2 : ℝ) ^ ((γ : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by
        have hγz : (r : ℤ) * ((s : ℤ) + 1) ≤ (γ : ℤ) := by exact_mod_cast hγ_lo
        have hr0 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
        nlinarith)
    have h1 : (2 : ℝ) ^ ((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) / (10 * ((t - s : ℕ) : ℝ) * (r : ℝ)) ≤ c :=
      div_le_div_of_nonneg_right hpow_ge (by positivity)
    linarith
  · -- Upper bound on `d_{G'}(u)` for `u ∈ A''`: `≤ θ = 40 (t - s) r^2 c ≤ 40 (t - s) r^2 d'`!
    intro u hu
    have h1 : ((G.neighborFinset u ∩ B'').card : ℝ) ≤ ((G.neighborFinset u ∩ B' S).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left (Finset.filter_subset _ _))
    have h2 : ((G.neighborFinset u ∩ B' S).card : ℝ) < θ := (Finset.mem_filter.mp hu).2
    have hθ_eq : θ = 40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 * c := by
      dsimp [θ, c]; field_simp; ring
    have h3 : 40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 * c ≤
        40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 * (((r : ℝ) * (B''.card : ℝ)) / (A''.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hd'_ge_c (by positivity)
    linarith

/-- Elementary growth bound for `iterated_key_lemma`:
if `2^16 ≤ r` and `6 * Nat.clog 2 r ≤ d`, then `160 * d * r^2 ≤ 2 ^ (d / 2)`. -/
lemma iter_growth_bound {r d : ℕ} (hr : 2 ^ 16 ≤ r) (hd : 6 * Nat.clog 2 r ≤ d) :
    160 * d * r ^ 2 ≤ 2 ^ (d / 2) := by
  have hclog_ge16 : 16 ≤ Nat.clog 2 r := le_clog_of_pow_le (by omega) hr
  have hr_le : r ≤ 2 ^ (Nat.clog 2 r) := Nat.le_pow_clog (by omega : 1 < 2) r
  have hr2 : r ^ 2 ≤ 2 ^ (2 * Nat.clog 2 r) := by
    rw [mul_comm 2 (Nat.clog 2 r), pow_mul]
    exact Nat.pow_le_pow_left hr_le 2
  let q : ℕ := d / 6
  have hq16 : 16 ≤ q := by dsimp [q]; omega
  have h160d : 160 * d ≤ 2 ^ q := by
    have hq_nat : ∀ m : ℕ, 16 ≤ m → 1050 * m ≤ 2 ^ m := by
      intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      induction k with
      | zero => norm_num
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 : 1050 * (16 + (k + 1)) ≤ 2 * (1050 * (16 + k)) := by omega
        calc 1050 * (16 + (k + 1))
            ≤ 2 * (1050 * (16 + k)) := h2
          _ ≤ 2 * 2 ^ (16 + k) := Nat.mul_le_mul_left 2 h1
          _ = 2 ^ (16 + (k + 1)) := by rw [← add_assoc, pow_succ, mul_comm]
    have hd_le : 160 * d ≤ 1050 * q := by dsimp [q]; omega
    exact hd_le.trans (hq_nat q hq16)
  have hexp : q + 2 * Nat.clog 2 r ≤ d / 2 := by dsimp [q]; omega
  calc 160 * d * r ^ 2
      ≤ 2 ^ q * 2 ^ (2 * Nat.clog 2 r) := Nat.mul_le_mul h160d hr2
    _ = 2 ^ (q + 2 * Nat.clog 2 r) := (pow_add 2 q (2 * Nat.clog 2 r)).symm
    _ ≤ 2 ^ (d / 2) := Nat.pow_le_pow_right (by omega) hexp

/-- **Iterated Key Lemma (`[JS23]` Lemma 4.2):**
Iteratively applies `random_regularization` until `t* - s* ≤ 6 * Nat.clog 2 r`. -/
lemma iterated_key_lemma {V : Type*} [Fintype V] [DecidableEq V]
    (r : ℕ) (hr : 2 ^ 16 ≤ r) :
    ∀ (gap : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (s t : ℕ),
      t - s = gap → 1 ≤ s → s < t →
      (0 : ℤ) ≤ 2 * (r : ℤ) * (s : ℤ) - (2 * (r : ℤ) - 1) * (t : ℤ) →
      IsBipartiteOn G A B → A.Nonempty → B.Nonempty →
      (∀ v ∈ B, G.degree v = r) →
      (∀ u ∈ A, G.degree u ≤ 2 ^ t) →
      (∀ u ∈ A, ∀ u' ∈ A, u ≠ u' →
        ((G.neighborFinset u ∩ G.neighborFinset u').card : ℝ) ≤
          (2 : ℝ) ^ (2 * (r : ℤ) * (s : ℤ) - (2 * (r : ℤ) - 1) * (t : ℤ))) →
      (2 : ℝ) ^ s * (A.card : ℝ) ≤ (G.edgeFinset.card : ℝ) →
      ∃ (s' t' : ℕ) (A' B' : Finset V),
        1 ≤ s' ∧ s' < t' ∧
        2 * (r : ℤ) * (s : ℤ) - (2 * (r : ℤ) - 1) * (t : ℤ) ≤ (s' : ℤ) ∧
        t' - s' ≤ 6 * Nat.clog 2 r ∧
        A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
        (∀ v ∈ B', G.neighborFinset v ⊆ A') ∧
        (2 : ℝ) ^ s' * (A'.card : ℝ) ≤ (r : ℝ) * (B'.card : ℝ) ∧
        ∀ u ∈ A', (G.neighborFinset u ∩ B').card ≤ 2 ^ t' := by
  intro gap
  induction gap using Nat.strong_induction_on with
  | h gap ih =>
    intro G _ A B s t hgap hs hst hinv_nn hbip hAne hBne hdegB hdegA hcodeg hedges
    classical
    by_cases hsmall : gap ≤ 6 * Nat.clog 2 r
    · refine ⟨s, t, A, B, hs, hst, ?_, by omega, le_rfl, le_rfl, hAne, hBne, ?_, ?_, ?_⟩
      · have h1 : (r : ℤ) * ((t : ℤ) - (s : ℤ)) ≥ 0 := mul_nonneg (Int.natCast_nonneg r) (by omega)
        have h2 : (2 * (r : ℤ) - 1) * ((t : ℤ) - (s : ℤ)) ≥ 0 := by nlinarith
        linarith
      · intro v hv u hu
        rcases hbip.2 v u ((SimpleGraph.mem_neighborFinset _ _ _).mp hu) with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h (Finset.disjoint_right.mp hbip.1 hv)
        · exact h
      · have hE : G.edgeFinset.card = r * B.card := by
          have h1 := bipartite_sum_degrees_right G hbip
          have h2 : ∑ v ∈ B, G.degree v = B.card * r := by
            rw [Finset.sum_congr rfl (fun v hv => hdegB v hv), Finset.sum_const, smul_eq_mul]
          rw [← h1, h2, mul_comm]
        have hEr : (G.edgeFinset.card : ℝ) = (r : ℝ) * (B.card : ℝ) := by exact_mod_cast hE
        linarith
      · intro u hu
        have h1 : (G.neighborFinset u ∩ B).card ≤ G.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_le_card Finset.inter_subset_left
        exact h1.trans (hdegA u hu)
    push Not at hsmall
    have hr1 : 1 ≤ r := by
      have : 1 ≤ 2 ^ 16 := by norm_num
      omega
    -- Check codegree bound for `random_regularization`: `2rs - (2r-1)t ≤ rs - (r-1)t`:
    have hcodeg1 : ∀ u ∈ A, ∀ u' ∈ A, u ≠ u' →
        ((G.neighborFinset u ∩ G.neighborFinset u').card : ℝ) ≤
          (2 : ℝ) ^ ((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) := by
      intro u hu u' hu' hne
      refine (hcodeg u hu u' hu' hne).trans (zpow_le_zpow_right₀ (by norm_num) ?_)
      have : (0 : ℤ) ≤ (r : ℤ) * ((t : ℤ) - (s : ℤ)) := mul_nonneg (Int.natCast_nonneg r) (by omega)
      linarith
    obtain ⟨A₁, B₁, hA1sub, hB1sub, hA1ne, hB1ne, hNv1, hd1_lb, hdeg1_ub⟩ :=
      random_regularization G A B hbip hAne hBne r s t hr1 hs hst hdegB hdegA hcodeg1 hedges
    let d₁ : ℝ := ((r : ℝ) * (B₁.card : ℝ)) / (A₁.card : ℝ)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hgrow : (160 : ℝ) * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((t - s) / 2) := by
      exact_mod_cast iter_growth_bound hr (by omega : 6 * Nat.clog 2 r ≤ t - s)
    -- Show `d₁ ≥ 2`!
    have hexp_ge : ((t - s : ℕ) : ℤ) ≤ (r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ) := by
      have h1 : (r : ℤ) * ((t : ℤ) - (s : ℤ)) ≤ (r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ) := by linarith
      have h2 : ((t - s : ℕ) : ℤ) = (t : ℤ) - (s : ℤ) := Int.ofNat_sub (le_of_lt hst)
      have hr_ge1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr1
      nlinarith
    have hd1_ge2 : 2 ≤ d₁ := by
      have hpow_ge : (2 : ℝ) ^ ((t - s) / 2) ≤ (2 : ℝ) ^ ((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ (by norm_num) (by
          have : (((t - s) / 2 : ℕ) : ℤ) ≤ ((t - s : ℕ) : ℤ) := by exact_mod_cast Nat.div_le_self _ _
          linarith)
      have h20 : 20 * ((t - s : ℕ) : ℝ) * (r : ℝ) ≤ (2 : ℝ) ^ ((t - s) / 2) := by
        have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have hts_nn : (0 : ℝ) ≤ ((t - s : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith [sq_nonneg ((r : ℝ) - 1)]
      have hdiv : 2 ≤ (2 : ℝ) ^ ((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) / (10 * ((t - s : ℕ) : ℝ) * (r : ℝ)) := by
        rw [le_div_iff₀ (by
          have : (0 : ℝ) < ((t - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - s)
          have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
          positivity)]
        linarith
      linarith
    let s₁ : ℕ := Nat.floor (Real.log d₁ / Real.log 2)
    let t₁ : ℕ := Nat.ceil (Real.log (40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 * d₁) / Real.log 2)
    have hs1_ge1 : 1 ≤ s₁ := by
      dsimp [s₁]; rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog2_pos))]
      rw [Nat.cast_one, le_div_iff₀ hlog2_pos, one_mul]
      exact Real.log_le_log (by norm_num) hd1_ge2
    have h40_ge2 : (2 : ℝ) ≤ 40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((t - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - s)
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      nlinarith
    have hs1_lt_t1 : s₁ < t₁ := by
      have h1 : (s₁ : ℝ) ≤ Real.log d₁ / Real.log 2 := Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog2_pos))
      have h2 : Real.log d₁ / Real.log 2 + 1 ≤ Real.log (40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 * d₁) / Real.log 2 := by
        rw [Real.log_mul (by positivity) (by linarith), add_div]
        have : 1 ≤ Real.log (40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2) / Real.log 2 := by
          rw [le_div_iff₀ hlog2_pos, one_mul]; exact Real.log_le_log (by norm_num) h40_ge2
        linarith
      have h3 : Real.log (40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 * d₁) / Real.log 2 ≤ (t₁ : ℝ) := Nat.le_ceil _
      have h4 : (s₁ : ℝ) < (t₁ : ℝ) := by linarith
      exact_mod_cast h4
    -- Show `t₁ - s₁ ≤ (t - s) / 2` (and hence `< gap`)!
    have hgap1_le : t₁ - s₁ ≤ (t - s) / 2 := by
      have hs1_gt : Real.log d₁ / Real.log 2 - 1 < (s₁ : ℝ) := Nat.sub_one_lt_floor _
      have ht1_lt : (t₁ : ℝ) < Real.log (40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 * d₁) / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by nlinarith)) (le_of_lt hlog2_pos))
      have hdiff_lt : (t₁ : ℝ) - (s₁ : ℝ) < Real.log (160 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2) / Real.log 2 := by
        have h1 : Real.log (40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 * d₁) =
            Real.log (40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2) + Real.log d₁ :=
          Real.log_mul (by positivity) (by linarith)
        have h2 : Real.log (160 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2) =
            Real.log 4 + Real.log (40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2) := by
          rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
        have hlog4 : Real.log 4 / Real.log 2 = 2 := by
          have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [this, Real.log_pow]; push_cast; field_simp
        rw [h1, add_div] at ht1_lt
        rw [h2, add_div, hlog4]
        linarith
      have hlog_le : Real.log (160 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2) / Real.log 2 ≤ (((t - s) / 2 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hlog2_pos]
        calc Real.log (160 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2)
            ≤ Real.log ((2 : ℝ) ^ ((t - s) / 2)) := Real.log_le_log (by linarith [h40_ge2]) hgrow
          _ = (((t - s) / 2 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      have hlt_r : ((t₁ - s₁ : ℕ) : ℝ) < (((t - s) / 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hs1_lt_t1)]; linarith
      have hlt_n : t₁ - s₁ < (t - s) / 2 := by exact_mod_cast hlt_r
      omega
    -- Show `(r : ℤ) * s - (r - 1) * t ≤ t₁`:
    have ht1_ge : (r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ) ≤ (t₁ : ℤ) := by
      have hprod_ge : (2 : ℝ) ^ ((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) ≤
          40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 * d₁ := by
        have h1 := mul_le_mul_of_nonneg_left hd1_lb (show (0 : ℝ) ≤ 40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 by positivity)
        have heq : 40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 *
            ((2 : ℝ) ^ ((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) / (10 * ((t - s : ℕ) : ℝ) * (r : ℝ))) =
            4 * (r : ℝ) * (2 : ℝ) ^ ((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) := by
          have : ((t - s : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : t - s ≠ 0)
          have : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
          field_simp; ring
        have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have hpos : 0 ≤ (2 : ℝ) ^ ((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ)) := by positivity
        nlinarith
      have hlog_ge : (((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ) : ℤ) : ℝ) ≤
          Real.log (40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 * d₁) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        calc (((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ) : ℤ) : ℝ) * Real.log 2
            = Real.log ((2 : ℝ) ^ ((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ))) := (Real.log_zpow 2 _).symm
          _ ≤ Real.log (40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 * d₁) := Real.log_le_log (by positivity) hprod_ge
      have hle_r : (((r : ℤ) * (s : ℤ) - ((r : ℤ) - 1) * (t : ℤ) : ℤ) : ℝ) ≤ ((t₁ : ℤ) : ℝ) := by
        have hce : Real.log (40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 * d₁) / Real.log 2 ≤ (t₁ : ℝ) := Nat.le_ceil _
        push_cast at hlog_ge ⊢; linarith
      exact_mod_cast hle_r
    -- Therefore `2 r s - (2 r - 1) t ≤ 2 r s₁ - (2 r - 1) t₁`!
    have hinv_mono : 2 * (r : ℤ) * (s : ℤ) - (2 * (r : ℤ) - 1) * (t : ℤ) ≤
        2 * (r : ℤ) * (s₁ : ℤ) - (2 * (r : ℤ) - 1) * (t₁ : ℤ) := by
      have h1 : 2 * (t₁ - s₁) ≤ t - s := by omega
      have h2 : 2 * ((t₁ : ℤ) - (s₁ : ℤ)) ≤ (t : ℤ) - (s : ℤ) := by omega
      have h3 : 2 * (r : ℤ) * ((t₁ : ℤ) - (s₁ : ℤ)) ≤ (r : ℤ) * ((t : ℤ) - (s : ℤ)) := by
        have hr0 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
        nlinarith
      linarith
    -- Build induced subgraph `G₁` on `A₁ ∪ B₁` and apply `ih`!
    let G₁ : SimpleGraph V :=
      { Adj := fun x y => G.Adj x y ∧ ((x ∈ A₁ ∧ y ∈ B₁) ∨ (x ∈ B₁ ∧ y ∈ A₁))
        symm := ⟨fun _ _ h => ⟨G.symm.symm _ _ h.1, h.2.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    have hG1_le : G₁ ≤ G := fun _ _ h => h.1
    have hG1_bip : IsBipartiteOn G₁ A₁ B₁ :=
      ⟨hbip.1.mono hA1sub hB1sub, fun _ _ h => h.2⟩
    have hG1_nbrB : ∀ v ∈ B₁, G₁.neighborFinset v = G.neighborFinset v := by
      intro v hv; ext u; simp only [SimpleGraph.mem_neighborFinset, G₁]
      constructor
      · exact fun h => h.1
      · intro hadj; exact ⟨hadj, Or.inr ⟨hv, hNv1 v hv ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)⟩⟩
    have hG1_degB : ∀ v ∈ B₁, G₁.degree v = r := fun v hv => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hG1_nbrB v hv, SimpleGraph.card_neighborFinset_eq_degree,
        hdegB v (hB1sub hv)]
    have hG1_nbrA : ∀ u ∈ A₁, G₁.neighborFinset u = G.neighborFinset u ∩ B₁ := by
      intro u hu; ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_inter, G₁]
      constructor
      · rintro ⟨hadj, ⟨_, hvB1⟩ | ⟨huB1, _⟩⟩
        · exact ⟨hadj, hvB1⟩
        · exact absurd (hA1sub hu) (Finset.disjoint_right.mp hbip.1 (hB1sub huB1))
      · rintro ⟨hadj, hvB1⟩; exact ⟨hadj, Or.inl ⟨hu, hvB1⟩⟩
    have hG1_degA : ∀ u ∈ A₁, G₁.degree u ≤ 2 ^ t₁ := by
      intro u hu
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hG1_nbrA u hu]
      have h1 := hdeg1_ub u hu
      have h2 : 40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 * d₁ ≤ (2 : ℝ) ^ t₁ := by
        have hce : Real.log (40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 * d₁) / Real.log 2 ≤ (t₁ : ℝ) := Nat.le_ceil _
        rw [div_le_iff₀ hlog2_pos] at hce
        have hexp := Real.exp_le_exp.mpr hce
        have hpos_arg : 0 < 40 * ((t - s : ℕ) : ℝ) * (r : ℝ) ^ 2 * d₁ := mul_pos (by linarith [h40_ge2]) (by linarith)
        rw [Real.exp_log hpos_arg, mul_comm (t₁ : ℝ) (Real.log 2), Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast] at hexp
        exact hexp
      have h3 : ((G.neighborFinset u ∩ B₁).card : ℝ) ≤ (2 : ℝ) ^ t₁ := h1.trans h2
      exact_mod_cast h3
    have hG1_edges : (2 : ℝ) ^ s₁ * (A₁.card : ℝ) ≤ (G₁.edgeFinset.card : ℝ) := by
      have hE1 : G₁.edgeFinset.card = r * B₁.card := by
        have h1 := bipartite_sum_degrees_right G₁ hG1_bip
        have h2 : ∑ v ∈ B₁, G₁.degree v = B₁.card * r := by
          rw [Finset.sum_congr rfl (fun v hv => hG1_degB v hv), Finset.sum_const, smul_eq_mul]
        rw [← h1, h2, mul_comm]
      have hE1_r : (G₁.edgeFinset.card : ℝ) = (r : ℝ) * (B₁.card : ℝ) := by exact_mod_cast hE1
      have hpow : (2 : ℝ) ^ s₁ ≤ d₁ := by
        have hfl : (s₁ : ℝ) ≤ Real.log d₁ / Real.log 2 := Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) (le_of_lt hlog2_pos))
        rw [le_div_iff₀ hlog2_pos] at hfl
        have hexp := Real.exp_le_exp.mpr hfl
        rw [Real.exp_log (by linarith), mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast] at hexp
        exact hexp
      have hA1_pos : (0 : ℝ) < (A₁.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA1ne
      rw [hE1_r]; dsimp [d₁] at hpow; rwa [le_div_iff₀ hA1_pos] at hpow
    have hG1_codeg : ∀ u ∈ A₁, ∀ u' ∈ A₁, u ≠ u' →
        ((G₁.neighborFinset u ∩ G₁.neighborFinset u').card : ℝ) ≤
          (2 : ℝ) ^ (2 * (r : ℤ) * (s₁ : ℤ) - (2 * (r : ℤ) - 1) * (t₁ : ℤ)) := by
      intro u hu u' hu' hne
      have hsub : G₁.neighborFinset u ∩ G₁.neighborFinset u' ⊆ G.neighborFinset u ∩ G.neighborFinset u' := by
        intro v hv; rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hG1_le ((SimpleGraph.mem_neighborFinset _ _ _).mp h1)),
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (hG1_le ((SimpleGraph.mem_neighborFinset _ _ _).mp h2))⟩
      have hcard : ((G₁.neighborFinset u ∩ G₁.neighborFinset u').card : ℝ) ≤
          ((G.neighborFinset u ∩ G.neighborFinset u').card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      exact (hcard.trans (hcodeg u (hA1sub hu) u' (hA1sub hu') hne)).trans (zpow_le_zpow_right₀ (by norm_num) hinv_mono)
    obtain ⟨s', t', A', B', hs', hst', hs'_lb, hgap', hA'sub, hB'sub, hA'ne, hB'ne, hNv', hedges', hdeg'⟩ :=
      ih (t₁ - s₁) (by omega) G₁ A₁ B₁ s₁ t₁ rfl hs1_ge1 hs1_lt_t1 (hinv_nn.trans hinv_mono)
        hG1_bip hA1ne hB1ne hG1_degB hG1_degA hG1_codeg hG1_edges
    refine ⟨s', t', A', B', hs', hst', hinv_mono.trans hs'_lb, hgap',
      hA'sub.trans hA1sub, hB'sub.trans hB1sub, hA'ne, hB'ne, ?_, hedges', ?_⟩
    · intro v hv; rw [← hG1_nbrB v (hB'sub hv)]; exact hNv' v hv
    · intro u hu
      have h1 : G.neighborFinset u ∩ B' = G₁.neighborFinset u ∩ B' := by
        rw [hG1_nbrA u (hA'sub hu)]
        ext v; simp only [Finset.mem_inter, and_assoc]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hB'sub h2, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
      rw [h1]; exact hdeg' u hu

/-- **Small-Codegree Regular Subgraph Lemma (`[JS23]` Lemma 5.1 + `almost_bireg_to_regular`):**
Any bipartite graph `G` on `(A, B)` with `r`-regular `B` (`r ≥ 10^86 * k^2`), `d_G(u) ≤ 2^t`,
`e(G) ≥ 2^s |A|`, and pairwise codegree `≤ 2^(2 r s - (2 r - 1) t - r)` contains a `k`-regular subgraph. -/
lemma small_codeg_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hbip : IsBipartiteOn G A B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (k r s t : ℕ) (hk : 1 ≤ k) (hr : 10 ^ 86 * k ^ 2 ≤ r)
    (hs : 1 ≤ s) (hst : s < t)
    (hexp_nn : (0 : ℤ) ≤ 2 * (r : ℤ) * (s : ℤ) - (2 * (r : ℤ) - 1) * (t : ℤ) - (r : ℤ))
    (hdegB : ∀ v ∈ B, G.degree v = r)
    (hdegA : ∀ u ∈ A, G.degree u ≤ 2 ^ t)
    (hcodeg : ∀ u ∈ A, ∀ u' ∈ A, u ≠ u' →
      ((G.neighborFinset u ∩ G.neighborFinset u').card : ℝ) ≤
        (2 : ℝ) ^ (2 * (r : ℤ) * (s : ℤ) - (2 * (r : ℤ) - 1) * (t : ℤ) - (r : ℤ)))
    (hedges : (2 : ℝ) ^ s * (A.card : ℝ) ≤ (G.edgeFinset.card : ℝ)) :
    HasKRegularSubgraph G k := by
  classical
  have hr16 : 2 ^ 16 ≤ r := by
    have hk1 : 1 ≤ k ^ 2 := by nlinarith
    have : 2 ^ 16 ≤ 10 ^ 86 := by norm_num
    nlinarith
  have hcodeg' : ∀ u ∈ A, ∀ u' ∈ A, u ≠ u' →
      ((G.neighborFinset u ∩ G.neighborFinset u').card : ℝ) ≤
        (2 : ℝ) ^ (2 * (r : ℤ) * (s : ℤ) - (2 * (r : ℤ) - 1) * (t : ℤ)) := by
    intro u hu u' hu' hne
    exact (hcodeg u hu u' hu' hne).trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  obtain ⟨s', t', A', B', _, hst', hs'_lb, hgap', hA'sub, hB'sub, hA'ne, hB'ne, hNv', hedges', hdeg'⟩ :=
    iterated_key_lemma r hr16 (t - s) G A B s t rfl hs hst (by omega) hbip hAne hBne hdegB hdegA hcodeg' hedges
  have hr_le_s' : r ≤ s' := by omega
  let G' : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ ((x ∈ A' ∧ y ∈ B') ∨ (x ∈ B' ∧ y ∈ A'))
      symm := ⟨fun _ _ h => ⟨G.symm.symm _ _ h.1, h.2.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hG'_le : G' ≤ G := fun _ _ h => h.1
  have hG'_bip : IsBipartiteOn G' A' B' :=
    ⟨hbip.1.mono hA'sub hB'sub, fun _ _ h => h.2⟩
  have hG'_degB : ∀ v ∈ B', G'.degree v = r := by
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnbr : G'.neighborFinset v = G.neighborFinset v := by
      ext u; simp only [SimpleGraph.mem_neighborFinset, G']
      exact ⟨fun h => h.1, fun hadj => ⟨hadj, Or.inr ⟨hv, hNv' v hv ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)⟩⟩⟩
    rw [hnbr, SimpleGraph.card_neighborFinset_eq_degree, hdegB v (hB'sub hv)]
  have hG'_degA : ∀ u ∈ A', G'.degree u ≤ 2 ^ t' := by
    intro u hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnbr : G'.neighborFinset u = G.neighborFinset u ∩ B' := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_inter, G']
      constructor
      · rintro ⟨hadj, ⟨_, hvB'⟩ | ⟨huB', _⟩⟩
        · exact ⟨hadj, hvB'⟩
        · exact absurd (hA'sub hu) (Finset.disjoint_right.mp hbip.1 (hB'sub huB'))
      · rintro ⟨hadj, hvB'⟩; exact ⟨hadj, Or.inl ⟨hu, hvB'⟩⟩
    rw [hnbr]; exact hdeg' u hu
  have hA'_le_B' : A'.card ≤ B'.card := by
    have h1 : (r : ℝ) * (A'.card : ℝ) ≤ (2 : ℝ) ^ s' * (A'.card : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have : r ≤ 2 ^ s' := le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) hr_le_s')
      exact_mod_cast this
    have h2 : (r : ℝ) * (A'.card : ℝ) ≤ (r : ℝ) * (B'.card : ℝ) := h1.trans hedges'
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have h3 : (A'.card : ℝ) ≤ (B'.card : ℝ) := le_of_mul_le_mul_left h2 hr_pos
    exact_mod_cast h3
  let L : ℝ := (2 : ℝ) ^ (6 * Nat.clog 2 r)
  have hL_ge1 : 1 ≤ L := by dsimp [L]; exact one_le_pow₀ (by norm_num)
  have hbr : IsAlmostBiregular G' A' B' L r := by
    refine ⟨hG'_bip, hA'ne, hB'ne, hA'_le_B', hG'_degB, ?_⟩
    intro u hu
    have hA'_pos : (0 : ℝ) < (A'.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA'ne
    have h1 : (G'.degree u : ℝ) ≤ (2 : ℝ) ^ t' := by exact_mod_cast hG'_degA u hu
    have h2 : (2 : ℝ) ^ t' = (2 : ℝ) ^ (t' - s') * (2 : ℝ) ^ s' := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hst')]
    have h3 : (2 : ℝ) ^ (t' - s') ≤ L := by
      dsimp [L]; exact pow_le_pow_right₀ (by norm_num) hgap'
    have h4 : (2 : ℝ) ^ s' ≤ (r : ℝ) * (B'.card : ℝ) / (A'.card : ℝ) := by
      rwa [le_div_iff₀ hA'_pos]
    calc (G'.degree u : ℝ) ≤ (2 : ℝ) ^ (t' - s') * (2 : ℝ) ^ s' := by linarith
      _ ≤ L * ((r : ℝ) * (B'.card : ℝ) / (A'.card : ℝ)) := mul_le_mul h3 h4 (by positivity) (by positivity)
  -- Check `10^42 * k * (log₂(2 L) + 2)^(3/2) ≤ r`!
  -- Notice `log₂(2 L) + 2 = 6 * Nat.clog 2 r + 3`, and `(6 * Nat.clog 2 r + 3)^3 ≤ r` for `r ≥ 10^86`!
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogL : Real.log (2 * L) / Real.log 2 + 2 = (6 * (Nat.clog 2 r : ℝ) + 3) := by
    dsimp [L]
    have h2L : 2 * (2 : ℝ) ^ (6 * Nat.clog 2 r) = (2 : ℝ) ^ (6 * Nat.clog 2 r + 1) := by rw [pow_succ, mul_comm]
    rw [h2L, Real.log_pow, mul_div_cancel_right₀ _ (ne_of_gt hlog2_pos)]
    push_cast; ring
  have hclog_cube : (6 * (Nat.clog 2 r : ℝ) + 3) ^ 3 ≤ (r : ℝ) := by
    -- Let `c = Nat.clog 2 r`. Since `r ≥ 10^86 > 2^256`, `c ≥ 256` and `r > 2^(c - 1)`!
    -- For `c ≥ 256`, `(6 c + 3)^3 ≤ 2^(c - 1) ≤ r`!
    have h2_256 : 2 ^ 256 ≤ r := by
      have hk1 : 1 ≤ k ^ 2 := by nlinarith
      have : 2 ^ 256 ≤ 10 ^ 86 := by norm_num
      nlinarith
    have hc256 : 256 ≤ Nat.clog 2 r := le_clog_of_pow_le (by omega) h2_256
    have hnat : ∀ m : ℕ, 256 ≤ m → (6 * m + 3) ^ 3 ≤ 2 ^ (m - 1) := by
      intro m hm
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
      induction j with
      | zero => norm_num
      | succ j ih =>
        have h1 := ih (by omega)
        have h2 : (6 * (256 + (j + 1)) + 3) ^ 3 ≤ 2 * (6 * (256 + j) + 3) ^ 3 := by
          set a := 6 * (256 + j) + 3
          have ha : 1539 ≤ a := by dsimp [a]; omega
          have heq_lhs : 6 * (256 + (j + 1)) + 3 = a + 6 := by dsimp [a]; omega
          rw [heq_lhs]
          have hz : ((a + 6 : ℕ) : ℤ) ^ 3 ≤ 2 * (a : ℤ) ^ 3 := by
            have haz : (1539 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
            have hdiff : 2 * (a : ℤ) ^ 3 - ((a + 6 : ℕ) : ℤ) ^ 3 =
                (a : ℤ) ^ 2 * ((a : ℤ) - 18) - 108 * (a : ℤ) - 216 := by push_cast; ring
            have h1 : 1500 * (a : ℤ) ^ 2 ≤ (a : ℤ) ^ 2 * ((a : ℤ) - 18) := by
              rw [mul_comm (1500 : ℤ)]
              exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg (a : ℤ))
            have h2 : 1500 * (a : ℤ) ≤ (a : ℤ) ^ 2 := by
              rw [sq]
              exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
            linarith
          exact_mod_cast hz
        calc (6 * (256 + (j + 1)) + 3) ^ 3
            ≤ 2 * (6 * (256 + j) + 3) ^ 3 := h2
          _ ≤ 2 * 2 ^ (256 + j - 1) := Nat.mul_le_mul_left 2 h1
          _ = 2 ^ (256 + (j + 1) - 1) := by
              have heq : 256 + (j + 1) - 1 = (256 + j - 1) + 1 := by omega
              rw [heq, pow_succ, mul_comm]
    have hr_gt : 2 ^ (Nat.clog 2 r - 1) < r := Nat.pow_pred_clog_lt_self (by omega : 1 < 2) (by omega)
    have hle_nat : (6 * Nat.clog 2 r + 3) ^ 3 ≤ r := (hnat (Nat.clog 2 r) hc256).trans (le_of_lt hr_gt)
    exact_mod_cast hle_nat
  have hrpow_le : (6 * (Nat.clog 2 r : ℝ) + 3) ^ (3 / 2 : ℝ) ≤ (r : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : ((6 * (Nat.clog 2 r : ℝ) + 3) ^ (3 / 2 : ℝ)) ^ 2 ≤ ((r : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num; exact hclog_cube
    exact le_of_sq_le_sq h1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hcond : (10 ^ 42 : ℝ) * (k : ℝ) * (Real.log (2 * L) / Real.log 2 + 2) ^ (3 / 2 : ℝ) ≤ (r : ℝ) := by
    rw [hlogL]
    have h1 : (10 ^ 42 : ℝ) * (k : ℝ) ≤ (r : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : ((10 ^ 42 : ℝ) * (k : ℝ)) ^ 2 ≤ ((r : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((r : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        have hr_r : (10 ^ 86 : ℝ) * (k : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast hr
        have : ((10 ^ 42 : ℝ) * (k : ℝ)) ^ 2 = (10 ^ 84 : ℝ) * (k : ℝ) ^ 2 := by ring
        nlinarith [sq_nonneg (k : ℝ)]
      exact le_of_sq_le_sq hsq (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hprod := mul_le_mul h1 hrpow_le (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hrr : (r : ℝ) ^ (1 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) = (r : ℝ) := by
      rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < r))]; norm_num
    linarith
  exact (almost_bireg_to_regular G' A' B' L r k hL_ge1 hk hbr hcond).mono hG'_le

/-- **Codegree-Free Key Lemma Corollary (`[JS23]` Lemma 5.2):**
Given a bipartite graph `G` on `(A, B)` with `r`-regular `B` (`r ≥ (4 k + 2) * 10^86 * k^2`),
`1 ≤ s < t`, `6 * r * (t - s) ≤ t`, `d_G(u) ≤ 2^t` for `u ∈ A`, and `4 * (2 k + 1)^2 * 2^s * |A| ≤ e(G)`,
`G` contains a `k`-regular subgraph! -/
lemma key_lemma_cor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    (hbip : IsBipartiteOn G A B) (hAne : A.Nonempty) (_hBne : B.Nonempty)
    (k r s t : ℕ) (hk : 1 ≤ k) (hr : (4 * k + 2) * 10 ^ 86 * k ^ 2 ≤ r)
    (hs : 1 ≤ s) (hst : s < t) (hgap : 6 * r * (t - s) ≤ t)
    (hdegB : ∀ v ∈ B, G.degree v = r)
    (hdegA : ∀ u ∈ A, G.degree u ≤ 2 ^ t)
    (hedges : 4 * (2 * k + 1) ^ 2 * (2 : ℝ) ^ s * (A.card : ℝ) ≤ (G.edgeFinset.card : ℝ)) :
    HasKRegularSubgraph G k := by
  classical
  by_cases hreg : HasKRegularSubgraph G k
  · exact hreg
  obtain ⟨G₁, _, hG1_le, hG1_bip, hG1_edges, hG1_codeg⟩ :=
    clean_large_codegrees G A B hbip k (2 ^ t) hk hreg hdegA
  have hE_eq : G.edgeFinset.card = r * B.card := by
    have h1 := bipartite_sum_degrees_right G hbip
    have h2 : ∑ v ∈ B, G.degree v = B.card * r := by
      rw [Finset.sum_congr rfl (fun v hv => hdegB v hv), Finset.sum_const, smul_eq_mul]
    rw [← h1, h2, mul_comm]
  -- Filter `B` to `B_t := {v ∈ B : G₁.degree v ≥ r'}` where `r' := (r + 4 * k + 1) / (4 * k + 2)` (`⌈r / (4 k + 2)⌉`)!
  let r' : ℕ := (r + 4 * k + 1) / (4 * k + 2)
  have hr'_ge : 10 ^ 86 * k ^ 2 ≤ r' := by
    dsimp [r']; rw [Nat.le_div_iff_mul_le (by omega : 0 < 4 * k + 2)]
    calc 10 ^ 86 * k ^ 2 * (4 * k + 2) = (4 * k + 2) * 10 ^ 86 * k ^ 2 := by ring
      _ ≤ r := hr
      _ ≤ r + 4 * k + 1 := by omega
  have hr'_ceil : r ≤ (4 * k + 2) * r' := by
    have h1 : r + 4 * k + 1 < (4 * k + 2) * (r' + 1) := Nat.lt_mul_div_succ (r + 4 * k + 1) (by omega)
    have h2 : (4 * k + 2) * (r' + 1) = (4 * k + 2) * r' + (4 * k + 2) := by ring
    omega
  have hr'_pred : (4 * k + 2) * (r' - 1) ≤ r := by
    have h1 : (4 * k + 2) * r' ≤ r + 4 * k + 1 := Nat.mul_div_le (r + 4 * k + 1) (4 * k + 2)
    have hr'_pos1 : 1 ≤ r' := by
      have hk1 : 1 ≤ k ^ 2 := by nlinarith
      have : 1 ≤ 10 ^ 86 := by norm_num
      nlinarith
    have h2 : (4 * k + 2) * (r' - 1) + (4 * k + 2) = (4 * k + 2) * r' := by
      rw [← mul_add_one, Nat.sub_add_cancel hr'_pos1]
    omega
  have hr'_le : 2 * k * r' ≤ r := by
    have h1 : (4 * k + 2) * r' ≤ r + 4 * k + 1 := Nat.mul_div_le (r + 4 * k + 1) (4 * k + 2)
    have h2 : 4 * k + 2 ≤ r' := by
      have hk1 : 1 ≤ k := hk
      nlinarith
    nlinarith
  have hr'_pos : 1 ≤ r' := by
    have hk1 : 1 ≤ k ^ 2 := by nlinarith
    have : 1 ≤ 10 ^ 86 := by norm_num
    nlinarith
  let B_t : Finset V := B.filter (fun v => r' ≤ G₁.degree v)
  have hBt_sub : B_t ⊆ B := Finset.filter_subset _ _
  -- Bound edges in `G₁` incident to `B \ B_t`: at most `|B| * (r' - 1) ≤ |B| * r / (4 k + 2) = e(G) / (4 k + 2) ≤ e(G₁) / 2`!
  have hBt_edges : G₁.edgeFinset.card ≤ 2 * ∑ v ∈ B_t, G₁.degree v := by
    have hsum : ∑ v ∈ B, G₁.degree v = G₁.edgeFinset.card := bipartite_sum_degrees_right G₁ hG1_bip
    have hsplit : ∑ v ∈ B, G₁.degree v = (∑ v ∈ B_t, G₁.degree v) + ∑ v ∈ B \ B_t, G₁.degree v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBt_sub]
    have hlow : ∑ v ∈ B \ B_t, G₁.degree v ≤ B.card * (r' - 1) := by
      calc ∑ v ∈ B \ B_t, G₁.degree v
          ≤ ∑ _v ∈ B \ B_t, (r' - 1) := Finset.sum_le_sum (fun v hv => by
              have hnot : v ∉ B_t := (Finset.mem_sdiff.mp hv).2
              have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
              have hlt : G₁.degree v < r' := by
                by_contra hge; push Not at hge
                exact hnot (Finset.mem_filter.mpr ⟨hvB, hge⟩)
              omega)
        _ = (B \ B_t).card * (r' - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ B.card * (r' - 1) := Nat.mul_le_mul_right (r' - 1) (Finset.card_le_card Finset.sdiff_subset)
    have hlow2 : 2 * (B.card * (r' - 1)) ≤ G₁.edgeFinset.card := by
      have h1 : (4 * k + 2) * (B.card * (r' - 1)) ≤ G.edgeFinset.card := by
        rw [hE_eq]
        have heq : (4 * k + 2) * (B.card * (r' - 1)) = ((4 * k + 2) * (r' - 1)) * B.card := by ring
        rw [heq]; exact Nat.mul_le_mul_right B.card hr'_pred
      have h2 : (2 * k + 1) * (2 * (B.card * (r' - 1))) ≤ (2 * k + 1) * G₁.edgeFinset.card := by
        have heq : (2 * k + 1) * (2 * (B.card * (r' - 1))) = (4 * k + 2) * (B.card * (r' - 1)) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    omega
  -- Trim `G₁` on `(A, B_t)` to `r'`-regular on `B_t`!
  have hdegBt : ∀ v ∈ B_t, r' ≤ (G₁.neighborFinset v ∩ A).card := by
    intro v hv
    have hsub : G₁.neighborFinset v ⊆ A := fun u hu => by
      rcases hG1_bip.2 v u ((SimpleGraph.mem_neighborFinset _ _ _).mp hu) with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h (Finset.disjoint_right.mp hG1_bip.1 (hBt_sub hv))
      · exact h
    rw [Finset.inter_eq_left.mpr hsub, SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.mem_filter.mp hv).2
  obtain ⟨G₂, _, hG2_le, hG2_bip, hG2_degB⟩ :=
    bipartite_trim_right_deg G₁ A B_t (hbip.1.mono le_rfl hBt_sub) r' hdegBt
  have hG2_E : G₂.edgeFinset.card = r' * B_t.card := by
    have h1 := bipartite_sum_degrees_right G₂ hG2_bip
    have h2 : ∑ v ∈ B_t, G₂.degree v = B_t.card * r' := by
      rw [Finset.sum_congr rfl (fun v hv => hG2_degB v hv), Finset.sum_const, smul_eq_mul]
    rw [← h1, h2, mul_comm]
  -- Check `2^s * |A| ≤ e(G₂)`:
  have hG2_edges : (2 : ℝ) ^ s * (A.card : ℝ) ≤ (G₂.edgeFinset.card : ℝ) := by
    have hsum_le : ∑ v ∈ B_t, G₁.degree v ≤ B_t.card * r := by
      calc ∑ v ∈ B_t, G₁.degree v
          ≤ ∑ _v ∈ B_t, r := Finset.sum_le_sum (fun v hv =>
              (SimpleGraph.degree_le_of_le hG1_le).trans (le_of_eq (hdegB v (hBt_sub hv))))
        _ = B_t.card * r := by rw [Finset.sum_const, smul_eq_mul]
    have hnat : G.edgeFinset.card ≤ 4 * (2 * k + 1) ^ 2 * G₂.edgeFinset.card := by
      rw [hG2_E]
      have h1 : G₁.edgeFinset.card ≤ 2 * (B_t.card * r) := by omega
      have h2 : B_t.card * r ≤ B_t.card * ((4 * k + 2) * r') := Nat.mul_le_mul_left B_t.card hr'_ceil
      have h3 : G₁.edgeFinset.card ≤ 2 * (4 * k + 2) * (r' * B_t.card) := by
        have : 2 * (B_t.card * ((4 * k + 2) * r')) = 2 * (4 * k + 2) * (r' * B_t.card) := by ring
        omega
      have h4 : (2 * k + 1) * G₁.edgeFinset.card ≤ (2 * k + 1) * (2 * (4 * k + 2) * (r' * B_t.card)) :=
        Nat.mul_le_mul_left (2 * k + 1) h3
      have heq : (2 * k + 1) * (2 * (4 * k + 2) * (r' * B_t.card)) = 4 * (2 * k + 1) ^ 2 * (r' * B_t.card) := by ring
      omega
    have hnat_r : (G.edgeFinset.card : ℝ) ≤ 4 * (2 * (k : ℝ) + 1) ^ 2 * (G₂.edgeFinset.card : ℝ) := by exact_mod_cast hnat
    have hpos : (0 : ℝ) < 4 * (2 * (k : ℝ) + 1) ^ 2 := by positivity
    nlinarith
  -- Verify exponent `2 r' s - (2 r' - 1) t - r' ≥ (1 - 1 / (2 k)) * t` and `codeg ≤ 2 ^ (2 r' s - (2 r' - 1) t - r')`!
  have hexp_ge : (t : ℤ) - (t : ℤ) / (2 * (k : ℤ)) ≤
      2 * (r' : ℤ) * (s : ℤ) - (2 * (r' : ℤ) - 1) * (t : ℤ) - (r' : ℤ) := by
    have h1 : 2 * (r' : ℤ) * (s : ℤ) - (2 * (r' : ℤ) - 1) * (t : ℤ) - (r' : ℤ) =
        (t : ℤ) - (r' : ℤ) * (2 * ((t : ℤ) - (s : ℤ)) + 1) := by ring
    rw [h1]
    have h2 : 2 * ((t : ℤ) - (s : ℤ)) + 1 ≤ 3 * ((t : ℤ) - (s : ℤ)) := by omega
    have h3 : (r' : ℤ) * (2 * ((t : ℤ) - (s : ℤ)) + 1) ≤ (r' : ℤ) * (3 * ((t : ℤ) - (s : ℤ))) :=
      mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg r')
    have h4 : 2 * (k : ℤ) * ((r' : ℤ) * (3 * ((t : ℤ) - (s : ℤ)))) ≤ (t : ℤ) := by
      have hgap_z : 6 * (r : ℤ) * ((t : ℤ) - (s : ℤ)) ≤ (t : ℤ) := by
        have hgz : ((6 * r * (t - s) : ℕ) : ℤ) ≤ (t : ℤ) := by exact_mod_cast hgap
        push_cast [Nat.cast_sub (le_of_lt hst)] at hgz
        linarith
      have hr'_z : 2 * (k : ℤ) * (r' : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr'_le
      have hts_nn : (0 : ℤ) ≤ (t : ℤ) - (s : ℤ) := by omega
      nlinarith
    have h5 : (r' : ℤ) * (3 * ((t : ℤ) - (s : ℤ))) ≤ (t : ℤ) / (2 * (k : ℤ)) :=
      (Int.le_ediv_iff_mul_le (by omega : (0 : ℤ) < 2 * (k : ℤ))).mpr (by linarith)
    linarith
  have hBt_ne : B_t.Nonempty := Finset.card_pos.mp (by
    have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAne
    have hpos : (0 : ℝ) < (G₂.edgeFinset.card : ℝ) := lt_of_lt_of_le (by positivity) hG2_edges
    have hpos_n : 0 < G₂.edgeFinset.card := by exact_mod_cast hpos
    rw [hG2_E] at hpos_n; nlinarith)
  have hG2_codeg : ∀ u ∈ A, ∀ u' ∈ A, u ≠ u' →
      ((G₂.neighborFinset u ∩ G₂.neighborFinset u').card : ℝ) ≤
        (2 : ℝ) ^ (2 * (r' : ℤ) * (s : ℤ) - (2 * (r' : ℤ) - 1) * (t : ℤ) - (r' : ℤ)) := by
    intro u hu u' hu' hne
    have hsub : G₂.neighborFinset u ∩ G₂.neighborFinset u' ⊆ G₁.neighborFinset u ∩ G₁.neighborFinset u' := by
      intro v hv; rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hG2_le ((SimpleGraph.mem_neighborFinset _ _ _).mp h1)),
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (hG2_le ((SimpleGraph.mem_neighborFinset _ _ _).mp h2))⟩
    have hcard_le : ((G₂.neighborFinset u ∩ G₂.neighborFinset u').card : ℝ) ≤
        ((G₁.neighborFinset u ∩ G₁.neighborFinset u').card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    have hpowk := hG1_codeg u hu u' hu' hne
    -- Show `(2 k^2)^k * (2^t)^(k - 1) ≤ (2 ^ (2 r' s - (2 r' - 1) t - r'))^k`!
    -- Equivalently: `(2 k^2)^k ≤ 2 ^ (k * exp - (k - 1) * t)`.
    -- Since `exp ≥ t - t / (2 k)`, `k * exp - (k - 1) * t ≥ t - k * (t / (2 k)) ≥ t / 2 ≥ 3 * r`!
    -- And `2 * k^2 ≤ 2 ^ (3 * r / k)` since `r ≥ 10^86 * k^2`!
    have hexp_k : (k : ℤ) * (2 * (r' : ℤ) * (s : ℤ) - (2 * (r' : ℤ) - 1) * (t : ℤ) - (r' : ℤ)) -
        ((k : ℤ) - 1) * (t : ℤ) ≥ (k : ℤ) * (3 * (k : ℤ) + 2) := by
      have ht_ge : 6 * r ≤ t := by
        have : 1 ≤ t - s := by omega
        have : 6 * r * 1 ≤ 6 * r * (t - s) := Nat.mul_le_mul_left (6 * r) this
        omega
      have hdiv_le : 2 * (k : ℤ) * ((t : ℤ) / (2 * (k : ℤ))) ≤ (t : ℤ) := by
        rw [mul_comm]; exact Int.ediv_mul_le (t : ℤ) (by omega)
      have h1 : (k : ℤ) * ((t : ℤ) - (t : ℤ) / (2 * (k : ℤ))) - ((k : ℤ) - 1) * (t : ℤ) =
          (t : ℤ) - (k : ℤ) * ((t : ℤ) / (2 * (k : ℤ))) := by ring
      have h2 : 2 * ((t : ℤ) - (k : ℤ) * ((t : ℤ) / (2 * (k : ℤ)))) ≥ (t : ℤ) := by linarith
      have hr_big : 2 * (k : ℤ) * (3 * (k : ℤ) + 2) ≤ 6 * (r : ℤ) := by
        have : (4 * k + 2) * 10 ^ 86 * k ^ 2 ≤ r := hr
        have hk1 : 1 ≤ k := hk
        nlinarith
      have h3 : (k : ℤ) * (2 * (r' : ℤ) * (s : ℤ) - (2 * (r' : ℤ) - 1) * (t : ℤ) - (r' : ℤ)) ≥
          (k : ℤ) * ((t : ℤ) - (t : ℤ) / (2 * (k : ℤ))) :=
        mul_le_mul_of_nonneg_left hexp_ge (Int.natCast_nonneg k)
      linarith
    have h2k2_le : (2 * (k : ℝ) ^ 2) ^ k * ((2 ^ t : ℕ) : ℝ) ^ (k - 1) ≤
        ((2 : ℝ) ^ (2 * (r' : ℤ) * (s : ℤ) - (2 * (r' : ℤ) - 1) * (t : ℤ) - (r' : ℤ))) ^ k := by
      have h2k2 : 2 * k ^ 2 ≤ 2 ^ (3 * k + 2) := by
        have hk_le : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
        calc 2 * k ^ 2 ≤ 2 * (2 ^ k) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk_le 2)
          _ = 2 ^ (2 * k + 1) := by rw [← pow_mul, mul_comm k 2, ← pow_succ']
          _ ≤ 2 ^ (3 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2k2_r : (2 * (k : ℝ) ^ 2) ^ k ≤ (2 : ℝ) ^ ((k : ℤ) * (3 * (k : ℤ) + 2)) := by
        have h1 : (2 * (k : ℝ) ^ 2) ^ k ≤ ((2 : ℝ) ^ (3 * k + 2)) ^ k :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2k2) k
        rw [← pow_mul, ← zpow_natCast (2 : ℝ) ((3 * k + 2) * k)] at h1
        have heq : (((3 * k + 2) * k : ℕ) : ℤ) = (k : ℤ) * (3 * (k : ℤ) + 2) := by push_cast; ring
        rwa [heq] at h1
      have hpow_t : ((2 ^ t : ℕ) : ℝ) ^ (k - 1) = (2 : ℝ) ^ (((k : ℤ) - 1) * (t : ℤ)) := by
        push_cast; rw [← pow_mul, ← zpow_natCast]
        congr 1; push_cast [Nat.cast_sub hk]; ring
      have hrhs : ((2 : ℝ) ^ (2 * (r' : ℤ) * (s : ℤ) - (2 * (r' : ℤ) - 1) * (t : ℤ) - (r' : ℤ))) ^ k =
          (2 : ℝ) ^ ((k : ℤ) * (2 * (r' : ℤ) * (s : ℤ) - (2 * (r' : ℤ) - 1) * (t : ℤ) - (r' : ℤ))) := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm]
      rw [hpow_t, hrhs]
      calc (2 * (k : ℝ) ^ 2) ^ k * (2 : ℝ) ^ (((k : ℤ) - 1) * (t : ℤ))
          ≤ (2 : ℝ) ^ ((k : ℤ) * (3 * (k : ℤ) + 2)) * (2 : ℝ) ^ (((k : ℤ) - 1) * (t : ℤ)) :=
            mul_le_mul_of_nonneg_right h2k2_r (by positivity)
        _ = (2 : ℝ) ^ ((k : ℤ) * (3 * (k : ℤ) + 2) + ((k : ℤ) - 1) * (t : ℤ)) :=
            (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _).symm
        _ ≤ (2 : ℝ) ^ ((k : ℤ) * (2 * (r' : ℤ) * (s : ℤ) - (2 * (r' : ℤ) - 1) * (t : ℤ) - (r' : ℤ))) :=
            zpow_le_zpow_right₀ (by norm_num) (by linarith)
    have hpow_g2 : ((G₂.neighborFinset u ∩ G₂.neighborFinset u').card : ℝ) ^ k ≤
        ((2 : ℝ) ^ (2 * (r' : ℤ) * (s : ℤ) - (2 * (r' : ℤ) - 1) * (t : ℤ) - (r' : ℤ))) ^ k :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le k).trans (hpowk.trans h2k2_le)
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (by omega : k ≠ 0)
    linarith
  have hexp_nn : (0 : ℤ) ≤ 2 * (r' : ℤ) * (s : ℤ) - (2 * (r' : ℤ) - 1) * (t : ℤ) - (r' : ℤ) := by
    have hdiv : (t : ℤ) / (2 * (k : ℤ)) ≤ (t : ℤ) := by
      refine Int.ediv_le_of_le_mul (by omega) ?_
      have h1 : (1 : ℤ) ≤ 2 * (k : ℤ) := by omega
      calc (t : ℤ) = (t : ℤ) * 1 := (mul_one _).symm
        _ ≤ (t : ℤ) * (2 * (k : ℤ)) := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg t)
    linarith
  have hG2_degA : ∀ u ∈ A, G₂.degree u ≤ 2 ^ t := fun u hu =>
    (SimpleGraph.degree_le_of_le (hG2_le.trans hG1_le)).trans (hdegA u hu)
  exact (small_codeg_regular G₂ A B_t hG2_bip hAne hBt_ne k r' s t hk hr'_ge hs hst hexp_nn
    hG2_degB hG2_degA hG2_codeg hG2_edges).mono (hG2_le.trans hG1_le)

/-- Helper: given disjoint `A₀, B'` with `|A₀| ≤ 2 |B'|`, `B'.Nonempty`, and every `v ∈ B'`
having `≥ d` neighbors in `A₀` (`200 ≤ d`), there exist nonempty `A' ⊆ A₀` and `B'' ⊆ B'`
with `|A'| ≤ |B''|` and every `v ∈ B''` having `≥ d / 8` neighbors in `A'`. -/
lemma subsample_left_for_bireg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A₀ B' : Finset V)
    (hB'ne : B'.Nonempty) (hcard : A₀.card ≤ 2 * B'.card)
    (d : ℕ) (hd : 200 ≤ d)
    (hdeg : ∀ v ∈ B', d ≤ (G.neighborFinset v ∩ A₀).card) :
    ∃ (A' B'' : Finset V),
      A' ⊆ A₀ ∧ B'' ⊆ B' ∧ B''.Nonempty ∧ A'.card ≤ B''.card ∧
      ∀ v ∈ B'', d / 8 ≤ (G.neighborFinset v ∩ A').card := by
  classical
  let p : V → ℝ := fun u => if u ∈ A₀ then (1 / 4 : ℝ) else 0
  have hp : ∀ u, 0 ≤ p u ∧ p u ≤ 1 := fun u => by dsimp [p]; split_ifs <;> norm_num
  let Bg (S : Finset V) : Finset V := B'.filter (fun v => d / 8 ≤ (S ∩ (G.neighborFinset v ∩ A₀)).card)
  have hv_fail : ∀ v ∈ B',
      ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => v ∉ Bg S), bernWt p S ≤ 1 / 8 := by
    intro v hv
    let Tv : Finset V := G.neighborFinset v ∩ A₀
    have hTv_ge : d ≤ Tv.card := hdeg v hv
    have hsub : (Finset.univ : Finset (Finset V)).filter (fun S => v ∉ Bg S) ⊆
        (Finset.univ : Finset (Finset V)).filter
          (fun S => ((S ∩ Tv).card : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((1 / 4 : ℝ) * (Tv.card : ℝ))) := by
      intro S hS
      have hnot : v ∉ Bg S := (Finset.mem_filter.mp hS).2
      have hlt : (S ∩ Tv).card < d / 8 := by
        by_contra hge; push Not at hge
        exact hnot (Finset.mem_filter.mpr ⟨hv, hge⟩)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_⟩
      have h1 : ((S ∩ Tv).card : ℝ) ≤ ((d / 8 : ℕ) : ℝ) := by exact_mod_cast le_of_lt hlt
      have h2 : ((d / 8 : ℕ) : ℝ) ≤ (d : ℝ) / 8 := by
        have : 8 * (d / 8) ≤ d := Nat.mul_div_le d 8
        have : (8 : ℝ) * ((d / 8 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
        linarith
      have h3 : (d : ℝ) ≤ (Tv.card : ℝ) := by exact_mod_cast hTv_ge
      linarith
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => bernWt_nonneg hp S)
    have hch := bern_chernoff_lower hp Tv (q := 1 / 4) (δ := 1 / 2) (by norm_num)
      (fun u hu => by dsimp [p]; simp only [(Finset.mem_inter.mp hu).2, ↓reduceIte]; exact le_rfl) (by norm_num) (by norm_num)
    have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 * ((1 / 4 : ℝ) * (Tv.card : ℝ)) / 4)) ≤ 1 / 8 := by
      have hTv_r : (200 : ℝ) ≤ (Tv.card : ℝ) := by exact_mod_cast (le_trans hd hTv_ge)
      have h1 : Real.exp (-((1 / 2 : ℝ) ^ 2 * ((1 / 4 : ℝ) * (Tv.card : ℝ)) / 4)) ≤ Real.exp (-3) :=
        Real.exp_le_exp.mpr (by linarith)
      have h3 : (8 : ℝ) ≤ Real.exp 3 := by
        have hsum3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 3
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hsum3
        simp only [Nat.factorial, pow_zero, pow_one, div_one, zero_add, Nat.cast_one, Nat.cast_mul] at hsum3
        norm_num at hsum3; linarith
      have h4 : Real.exp (-3) ≤ 1 / 8 := by
        rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h3
      linarith
    linarith
  have hEB' : (7 / 8 : ℝ) * (B'.card : ℝ) ≤ ∑ S : Finset V, bernWt p S * ((Bg S).card : ℝ) := by
    have hcard : ∀ S : Finset V, ((Bg S).card : ℝ) = ∑ v ∈ B', if v ∈ Bg S then (1 : ℝ) else 0 := by
      intro S; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      apply congrArg (Nat.cast (R := ℝ)); apply congrArg Finset.card
      ext v; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, h⟩, fun h => h.2⟩
    simp_rw [hcard, Finset.mul_sum]; rw [Finset.sum_comm]
    have hper : ∀ v ∈ B', (7 / 8 : ℝ) ≤ ∑ S : Finset V, bernWt p S * (if v ∈ Bg S then (1 : ℝ) else 0) := by
      intro v hv
      have hcomp : (∑ S : Finset V, bernWt p S * (if v ∈ Bg S then (1 : ℝ) else 0)) +
          (∑ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S => v ∉ Bg S), bernWt p S) = 1 := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        have h1 : ∀ S : Finset V,
            bernWt p S * (if v ∈ Bg S then (1 : ℝ) else 0) + (if v ∉ Bg S then bernWt p S else 0) =
            bernWt p S := fun S => by by_cases h : v ∈ Bg S <;> simp [h]
        simp_rw [h1]; exact sum_bernWt_eq_one p
      linarith [hv_fail v hv]
    calc (7 / 8 : ℝ) * (B'.card : ℝ)
        = ∑ _v ∈ B', (7 / 8 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hper
  have hEA' : ∑ S : Finset V, bernWt p S * ((S ∩ A₀).card : ℝ) ≤ (1 / 2 : ℝ) * (B'.card : ℝ) := by
    rw [sum_bernWt_card_inter p A₀]
    have hsq : ∑ u ∈ A₀, p u = ∑ _u ∈ A₀, (1 / 4 : ℝ) := Finset.sum_congr rfl (fun u hu => by dsimp [p]; simp only [hu, ↓reduceIte])
    rw [hsq, Finset.sum_const, nsmul_eq_mul]
    have h1 : (A₀.card : ℝ) ≤ 2 * (B'.card : ℝ) := by exact_mod_cast hcard
    linarith
  have hE_diff : 0 ≤ ∑ S : Finset V,
      bernWt p S * (((Bg S).card : ℝ) - ((S ∩ A₀).card : ℝ) - (3 / 8 : ℝ) * (B'.card : ℝ)) := by
    have hrew : ∀ S : Finset V,
        bernWt p S * (((Bg S).card : ℝ) - ((S ∩ A₀).card : ℝ) - (3 / 8 : ℝ) * (B'.card : ℝ)) =
        bernWt p S * ((Bg S).card : ℝ) - bernWt p S * ((S ∩ A₀).card : ℝ) -
          ((3 / 8 : ℝ) * (B'.card : ℝ)) * bernWt p S := fun S => by ring
    simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_bernWt_eq_one]
    linarith
  have hex_S : ∃ S : Finset V, 0 ≤ ((Bg S).card : ℝ) - ((S ∩ A₀).card : ℝ) - (3 / 8 : ℝ) * (B'.card : ℝ) := by
    by_contra hall; push Not at hall
    have hpos_wt : ∃ S₀ : Finset V, 0 < bernWt p S₀ := by
      by_contra h0; push Not at h0
      linarith [sum_bernWt_eq_one p, Finset.sum_nonpos (s := (Finset.univ : Finset (Finset V))) (fun S _ => h0 S)]
    obtain ⟨S₀, hS0⟩ := hpos_wt
    have hlt := mul_neg_of_pos_of_neg hS0 (hall S₀)
    have hle := Finset.sum_nonpos (s := (Finset.univ : Finset (Finset V)).erase S₀)
      (fun S _ => mul_nonpos_of_nonneg_of_nonpos (bernWt_nonneg hp S) (le_of_lt (hall S)))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S₀)] at hE_diff
    linarith
  obtain ⟨S, hSgood⟩ := hex_S
  refine ⟨S ∩ A₀, Bg S, Finset.inter_subset_right, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · refine Finset.card_pos.mp ?_
    have hB'pos : (0 : ℝ) < (B'.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hB'ne
    have : (0 : ℝ) < ((Bg S).card : ℝ) := by
      have : (0 : ℝ) ≤ ((S ∩ A₀).card : ℝ) := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  · have : ((S ∩ A₀).card : ℝ) ≤ ((Bg S).card : ℝ) := by
      have : (0 : ℝ) ≤ (B'.card : ℝ) := Nat.cast_nonneg _; linarith
    exact_mod_cast this
  · intro v hv
    have h1 := (Finset.mem_filter.mp hv).2
    have heq : S ∩ (G.neighborFinset v ∩ A₀) = G.neighborFinset v ∩ (S ∩ A₀) := by
      ext u; simp [and_assoc, and_left_comm, and_comm]
    rwa [← heq]

private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  have hlt2 : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith only [hexp1, hsq, Real.exp_pos (1 / 2 : ℝ)]
  have h := Real.log_lt_log (Real.exp_pos _) hlt2
  rw [Real.log_exp] at h; exact le_of_lt h

set_option maxHeartbeats 1200000 in
/-- **Janzer–Sudakov Main Theorem (`[JS23]` Theorem 1.2 & Theorem 5.3):**
For every `k ≥ 1`, there exists `C > 0` such that every finite graph `G` with maximum degree `≤ Δ`
(`3 ≤ Δ`) and average degree `≥ C * Real.log (Real.log Δ)` contains a `k`-regular subgraph! -/
theorem janzer_sudakov_core (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ),
      3 ≤ Δ → 0 < Fintype.card V → (∀ v : V, G.degree v ≤ Δ) →
      C * Real.log (Real.log (Δ : ℝ)) * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) →
      HasKRegularSubgraph G k := by
  -- Fix `r := (4 * k + 2) * 10 ^ 96 * k ^ 3`, and `L_min` huge in terms of `r` and `k`!
  let r : ℕ := (4 * k + 2) * 10 ^ 96 * k ^ 3
  have hr_ge : (4 * k + 2) * 10 ^ 86 * k ^ 2 ≤ r := by
    dsimp [r]
    have hk1 : 1 ≤ k := hk
    have h1 : 10 ^ 86 * k ^ 2 ≤ 10 ^ 96 * k ^ 3 := by
      have : 10 ^ 86 ≤ 10 ^ 96 := by norm_num
      have : k ^ 2 ≤ k ^ 3 := by nlinarith
      nlinarith
    simpa [mul_assoc] using Nat.mul_le_mul_left (4 * k + 2) h1
  have hr_ge1 : 1 ≤ r := by
    dsimp [r]; have : 1 ≤ k ^ 3 := by nlinarith
    have : 1 ≤ 10 ^ 96 := by norm_num
    nlinarith
  let C_k : ℝ := 4 * (2 * (k : ℝ) + 1) ^ 2
  let L_min : ℝ := (10 ^ 10 * (1000 * C_k * (r : ℝ) ^ 2)) ^ 2 + 10 ^ 30
  have hLmin_pos : 0 < L_min := by dsimp [L_min]; positivity
  let Δ_thresh : ℝ := Real.exp (Real.exp L_min)
  have hloglog3_pos : 0 < Real.log (Real.log (3 : ℝ)) := by
    apply Real.log_pos
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : Real.log (Real.exp 1) < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  let C : ℝ := max (160 * (r : ℝ) ^ 2) ((Δ_thresh + 1) / Real.log (Real.log (3 : ℝ)))
  have hC_pos : 0 < C := lt_of_lt_of_le (by
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_ge1
    positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro V _ _ G _ Δ hΔ3 hVpos hΔ havg
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Step 0: Deduce `L_min ≤ L_ll := Real.log (Real.log Δ)` since `C * log (log Δ) ≤ avg deg ≤ Δ`!
  let L_ll : ℝ := Real.log (Real.log (Δ : ℝ))
  have havg_le_Δ : C * L_ll ≤ (Δ : ℝ) := by
    have hhand := G.sum_degrees_eq_twice_card_edges
    have hsum_le : ∑ v : V, G.degree v ≤ Fintype.card V * Δ := by
      calc ∑ v : V, G.degree v ≤ ∑ _v : V, Δ := Finset.sum_le_sum (fun v _ => hΔ v)
        _ = Fintype.card V * Δ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h2E_le : 2 * (G.edgeFinset.card : ℝ) ≤ (Δ : ℝ) * (Fintype.card V : ℝ) := by
      have : 2 * G.edgeFinset.card ≤ Fintype.card V * Δ := by omega
      have hcast : (2 * G.edgeFinset.card : ℝ) ≤ (Fintype.card V * Δ : ℝ) := by exact_mod_cast this
      linarith
    have hV_r_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hVpos
    nlinarith
  have hΔ_gt_thresh : Δ_thresh < (Δ : ℝ) := by
    have hlog_mono : Real.log (Real.log (3 : ℝ)) ≤ L_ll := by
      apply Real.log_le_log (Real.log_pos (by norm_num))
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hΔ3)
    have hC_ge : (Δ_thresh + 1) / Real.log (Real.log (3 : ℝ)) ≤ C := le_max_right _ _
    have h1 : Δ_thresh + 1 ≤ C * Real.log (Real.log (3 : ℝ)) := (div_le_iff₀ hloglog3_pos).mp hC_ge
    have h2 : C * Real.log (Real.log (3 : ℝ)) ≤ C * L_ll := mul_le_mul_of_nonneg_left hlog_mono (le_of_lt hC_pos)
    linarith
  have hLll_ge : L_min ≤ L_ll := by
    dsimp [L_ll, Δ_thresh] at hΔ_gt_thresh ⊢
    have h1 : Real.exp L_min < Real.log (Δ : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos _) hΔ_gt_thresh
      rwa [Real.log_exp] at this
    have h2 : L_min < Real.log (Real.log (Δ : ℝ)) := by
      have := Real.log_lt_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    exact le_of_lt h2
  have hLll_pos : 0 < L_ll := lt_of_lt_of_le hLmin_pos hLll_ge
  have hLll_ge30 : (10 ^ 30 : ℝ) ≤ L_ll := by
    have hsq : (0 : ℝ) ≤ (10 ^ 10 * (1000 * C_k * (r : ℝ) ^ 2)) ^ 2 := sq_nonneg _
    dsimp [L_min] at hLll_ge; linarith
  have havg160 : 160 * (r : ℝ) ^ 2 * L_ll * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    have h1 : 160 * (r : ℝ) ^ 2 ≤ C := le_max_left _ _
    have h2 : 160 * (r : ℝ) ^ 2 * L_ll ≤ C * L_ll := mul_le_mul_of_nonneg_right h1 (le_of_lt hLll_pos)
    have h3 : 160 * (r : ℝ) ^ 2 * L_ll * (Fintype.card V : ℝ) ≤ C * L_ll * (Fintype.card V : ℝ) :=
      mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
    linarith
  -- Step 1: Pass to bipartite `G₁ ≤ G` with `|E(G₁)| ≥ |E(G)| / 2`, then peel to min degree `≥ 30 * r^2 * L_ll`!
  obtain ⟨A₁, B₁, G₁, _, _, hG1_bip, hG1_le, hG1_edges⟩ := exists_bipartite_subgraph_half_edges G
  let d_peel : ℕ := Nat.floor (80 * (r : ℝ) ^ 2 * L_ll)
  have hd_peel_pos : 1 ≤ d_peel := by
    dsimp [d_peel]; rw [Nat.le_floor_iff (by positivity)]
    have : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
        nlinarith
    have : (1 : ℝ) ≤ L_ll := by linarith [hLll_ge30]
    rw [Nat.cast_one]; nlinarith
  have hG1_avg : d_peel * Fintype.card V ≤ 2 * G₁.edgeFinset.card := by
    have h1 : (d_peel : ℝ) ≤ 80 * (r : ℝ) ^ 2 * L_ll := Nat.floor_le (by positivity)
    have h2 : (G.edgeFinset.card : ℝ) ≤ 2 * (G₁.edgeFinset.card : ℝ) := by exact_mod_cast hG1_edges
    have h3 : (d_peel : ℝ) * (Fintype.card V : ℝ) ≤ 2 * (G₁.edgeFinset.card : ℝ) := by
      have : (d_peel : ℝ) * (Fintype.card V : ℝ) ≤ 80 * (r : ℝ) ^ 2 * L_ll * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      linarith
    exact_mod_cast h3
  obtain ⟨W, G₂, _, hWne, hG2_le, hG2_supp, hG2_deg⟩ :=
    exists_min_degree_subgraph G₁ d_peel hd_peel_pos hG1_avg hVpos
  -- Restrict `(A₁, B₁)` to `W`, and swap so `|A| ≤ |B|`!
  let A₂ : Finset V := W ∩ A₁
  let B₂ : Finset V := W ∩ B₁
  have hG2_bip0 : IsBipartiteOn G₂ A₂ B₂ := by
    refine ⟨hG1_bip.1.mono Finset.inter_subset_right Finset.inter_subset_right, ?_⟩
    intro x y hadj
    have ⟨hxW, hyW⟩ := hG2_supp x y hadj
    rcases hG1_bip.2 x y (hG2_le hadj) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨Finset.mem_inter.mpr ⟨hxW, hx⟩, Finset.mem_inter.mpr ⟨hyW, hy⟩⟩
    · exact Or.inr ⟨Finset.mem_inter.mpr ⟨hxW, hx⟩, Finset.mem_inter.mpr ⟨hyW, hy⟩⟩
  let A : Finset V := if A₂.card ≤ B₂.card then A₂ else B₂
  let B : Finset V := if A₂.card ≤ B₂.card then B₂ else A₂
  have hAB_le : A.card ≤ B.card := by dsimp [A, B]; split_ifs <;> omega
  have hG2_bip : IsBipartiteOn G₂ A B := by
    dsimp [A, B]; split_ifs
    · exact hG2_bip0
    · exact ⟨hG2_bip0.1.symm, fun x y h => (hG2_bip0.2 x y h).symm⟩
  have hB_subW : B ⊆ W := by dsimp [B]; split_ifs <;> exact Finset.inter_subset_left
  have hB_ne : B.Nonempty := by
    obtain ⟨w₀, hw0⟩ := hWne
    have hpos : 0 < (G₂.neighborFinset w₀).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hG2_deg w₀ hw0; omega
    obtain ⟨w₁, hw1⟩ := Finset.card_pos.mp hpos
    rcases hG2_bip.2 w₀ w₁ ((SimpleGraph.mem_neighborFinset _ _ _).mp hw1) with ⟨_, h⟩ | ⟨h, _⟩
    · exact ⟨w₁, h⟩
    · exact ⟨w₀, h⟩
  -- Trim `B` in `G₂` to exact degree `d_B := Nat.floor (30 * r^2 * L_ll)`!
  let d_B : ℕ := Nat.floor (30 * (r : ℝ) ^ 2 * L_ll)
  have hdB_le_G2 : ∀ v ∈ B, d_B ≤ (G₂.neighborFinset v ∩ A).card := by
    intro v hv
    have hsub : G₂.neighborFinset v ⊆ A := fun u hu => by
      rcases hG2_bip.2 v u ((SimpleGraph.mem_neighborFinset _ _ _).mp hu) with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h (Finset.disjoint_right.mp hG2_bip.1 hv)
      · exact h
    rw [Finset.inter_eq_left.mpr hsub, SimpleGraph.card_neighborFinset_eq_degree]
    have h1 := hG2_deg v (hB_subW hv)
    have h2 : (d_B : ℝ) ≤ 30 * (r : ℝ) ^ 2 * L_ll := Nat.floor_le (by positivity)
    have h3 : 80 * (r : ℝ) ^ 2 * L_ll - 1 < (d_peel : ℝ) := Nat.sub_one_lt_floor _
    have h4 : (d_peel : ℝ) ≤ 2 * (G₂.degree v : ℝ) := by exact_mod_cast h1
    have h5 : (10 : ℝ) * (r : ℝ) ^ 2 * L_ll ≥ 10 := by
      have : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
        nlinarith
      have : (1 : ℝ) ≤ L_ll := by linarith [hLll_ge30]
      nlinarith
    have h6 : (d_B : ℝ) ≤ (G₂.degree v : ℝ) := by linarith
    exact_mod_cast h6
  obtain ⟨H, _, hH_le, hH_bip, hH_degB⟩ := bipartite_trim_right_deg G₂ A B hG2_bip.1 d_B hdB_le_G2
  have hH_le_G : H ≤ G := hH_le.trans (hG2_le.trans hG1_le)
  have hH_deg_le_Δ : ∀ u ∈ A, H.degree u ≤ Δ := fun u _ =>
    (SimpleGraph.degree_le_of_le hH_le_G).trans (hΔ u)
  -- Step 2: Define threshold sequence `t₀ := ⌈r * √L_ll⌉`, `ℓ := ⌈10 * r * L_ll⌉`,
  -- `t_seq i := ⌈t₀ / (1 - 1 / (10 r))^i⌉`!
  let t₀ : ℕ := Nat.ceil ((r : ℝ) * Real.sqrt L_ll)
  let ℓ : ℕ := Nat.ceil (10 * (r : ℝ) * L_ll)
  let q_step : ℝ := 1 - 1 / (10 * (r : ℝ))
  have hq_pos : 0 < q_step := by
    dsimp [q_step]; have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
    have : 1 / (10 * (r : ℝ)) ≤ 1 / 10 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hq_lt1 : q_step < 1 := by
      dsimp [q_step]
      have : (0 : ℝ) < 1 / (10 * (r : ℝ)) := by positivity
      linarith
  let t_seq : ℕ → ℕ := fun i => Nat.ceil ((t₀ : ℝ) / q_step ^ i)
  have ht0_ge : (r : ℝ) * Real.sqrt L_ll ≤ (t₀ : ℝ) := Nat.le_ceil _
  have ht0_ge2 : 2 ≤ t₀ := by
    have h1 : (10 : ℝ) ≤ Real.sqrt L_ll := by
      have : (100 : ℝ) ≤ L_ll := by linarith [hLll_ge30]
      calc (10 : ℝ) = Real.sqrt 100 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ ≤ Real.sqrt L_ll := Real.sqrt_le_sqrt this
    have : (2 : ℝ) ≤ (t₀ : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
      nlinarith
    exact_mod_cast this
  have hℓ_pos : 1 ≤ ℓ := by
    dsimp [ℓ]; have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
    have : (1 : ℝ) ≤ L_ll := by linarith [hLll_ge30]
    have : (1 : ℝ) ≤ (Nat.ceil (10 * (r : ℝ) * L_ll) : ℝ) := le_trans (by nlinarith) (Nat.le_ceil _)
    exact_mod_cast this
  -- Prove `Δ ≤ 2 ^ (t_seq ℓ)`!
  have hΔ_le_tℓ : Δ ≤ 2 ^ (t_seq ℓ) := by
    -- `q_step ^ ℓ ≤ exp(- ℓ / (10 r)) ≤ exp(- L_ll) = 1 / log Δ`, so `t₀ / q_step^ℓ ≥ 2 * log Δ ≥ log₂ Δ`!
    have hq_exp : q_step ≤ Real.exp (-(1 / (10 * (r : ℝ)))) := by
      dsimp [q_step]; linarith [Real.add_one_le_exp (-(1 / (10 * (r : ℝ))))]
    have hq_pow : q_step ^ ℓ ≤ Real.exp (-L_ll) := by
      calc q_step ^ ℓ ≤ (Real.exp (-(1 / (10 * (r : ℝ))))) ^ ℓ := pow_le_pow_left₀ (le_of_lt hq_pos) hq_exp ℓ
        _ = Real.exp ((ℓ : ℝ) * (-(1 / (10 * (r : ℝ))))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (-L_ll) := Real.exp_le_exp.mpr (by
            have hℓ_ge : 10 * (r : ℝ) * L_ll ≤ (ℓ : ℝ) := Nat.le_ceil _
            have h1 : L_ll ≤ (ℓ : ℝ) / (10 * (r : ℝ)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
            have h2 : (ℓ : ℝ) * (-(1 / (10 * (r : ℝ)))) = -((ℓ : ℝ) / (10 * (r : ℝ))) := by ring
            linarith)
    have hlogΔ_pos : 0 < Real.log (Δ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Δ))
    have hexp_Lll : Real.exp (-L_ll) = (Real.log (Δ : ℝ))⁻¹ := by
      dsimp [L_ll]; rw [Real.exp_neg, Real.exp_log hlogΔ_pos]
    have hdiv_ge : Real.log (Δ : ℝ) / Real.log 2 ≤ (t₀ : ℝ) / q_step ^ ℓ := by
      have h1 : (t₀ : ℝ) / Real.exp (-L_ll) ≤ (t₀ : ℝ) / q_step ^ ℓ :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hq_pos ℓ) hq_pow
      rw [hexp_Lll, div_inv_eq_mul] at h1
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := log_two_ge_half
      have h2 : Real.log (Δ : ℝ) / Real.log 2 ≤ 2 * Real.log (Δ : ℝ) := by
        rw [div_le_iff₀ hlog2_pos]; nlinarith
      have ht0_r : (2 : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast ht0_ge2
      nlinarith
    have htℓ_ge : Real.log (Δ : ℝ) / Real.log 2 ≤ (t_seq ℓ : ℝ) := hdiv_ge.trans (Nat.le_ceil _)
    rw [div_le_iff₀ hlog2_pos] at htℓ_ge
    have hexp := Real.exp_le_exp.mpr htℓ_ge
    rw [Real.exp_log (by exact_mod_cast (by omega : 0 < Δ)), mul_comm, Real.exp_mul,
      Real.exp_log (by norm_num), Real.rpow_natCast] at hexp
    exact_mod_cast hexp
  have ht_mono : ∀ i j, i ≤ j → t_seq i ≤ t_seq j := by
    intro i j hij
    dsimp [t_seq]
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hq_pos j)
    exact pow_le_pow_of_le_one (le_of_lt hq_pos) (le_of_lt hq_lt1) hij
  -- Step 3: Partition `A` into `A_0` (`deg ≤ 2^(t_seq 0)`) and `A_i` (`2^(t_seq (i-1)) < deg ≤ 2^(t_seq i)`) for `i ∈ [1, ℓ]`!
  let A_0 : Finset V := A.filter (fun u => H.degree u ≤ 2 ^ (t_seq 0))
  let A_i : ℕ → Finset V := fun i => A.filter (fun u => 2 ^ (t_seq (i - 1)) < H.degree u ∧ H.degree u ≤ 2 ^ (t_seq i))
  have hA_cover : ∀ u ∈ A, u ∈ A_0 ∨ ∃ i ∈ Finset.Icc 1 ℓ, u ∈ A_i i := by
    intro u hu
    by_cases h0 : H.degree u ≤ 2 ^ (t_seq 0)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hu, h0⟩)
    · right; push Not at h0
      have hex : ∃ i ≤ ℓ, H.degree u ≤ 2 ^ (t_seq i) :=
        ⟨ℓ, le_rfl, (hH_deg_le_Δ u hu).trans hΔ_le_tℓ⟩
      classical
      let m := Nat.find hex
      have hm_spec := Nat.find_spec hex
      have hm_pos : 1 ≤ m := by
        by_contra hlt; have hm0 : m = 0 := by omega
        have := hm_spec.2; dsimp [m] at hm0; rw [hm0] at this; omega
      have hprev : 2 ^ (t_seq (m - 1)) < H.degree u := by
        by_contra hle; push Not at hle
        exact Nat.find_min hex (by omega : m - 1 < m) ⟨by omega, hle⟩
      exact ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_spec.1⟩, Finset.mem_filter.mpr ⟨hu, hprev, hm_spec.2⟩⟩
  -- For each `v ∈ B`, either `|N_H(v) ∩ A_0| ≥ d_B / 2` OR `∃ i ∈ Icc 1 ℓ, |N_H(v) ∩ A_i i| ≥ r`!
  have hdB_ge_2ℓr : 2 * ℓ * r + 2 ≤ d_B := by
    have h1 : (ℓ : ℝ) < 10 * (r : ℝ) * L_ll + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 30 * (r : ℝ) ^ 2 * L_ll - 1 < (d_B : ℝ) := Nat.sub_one_lt_floor _
    have h3 : (10 : ℝ) * (r : ℝ) ^ 2 * L_ll ≥ 10 * (r : ℝ) + 10 := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
      have hL1 : (100 : ℝ) ≤ L_ll := by linarith [hLll_ge30]
      nlinarith
    have h4 : 2 * (ℓ : ℝ) * (r : ℝ) + 2 < (d_B : ℝ) := by nlinarith
    have : 2 * ℓ * r + 2 < d_B := by exact_mod_cast h4
    omega
  have hv_split : ∀ v ∈ B,
      d_B / 2 ≤ (H.neighborFinset v ∩ A_0).card ∨
      ∃ i ∈ Finset.Icc 1 ℓ, r ≤ (H.neighborFinset v ∩ A_i i).card := by
    intro v hv
    by_cases h0 : d_B / 2 ≤ (H.neighborFinset v ∩ A_0).card
    · exact Or.inl h0
    · right; push Not at h0
      by_contra hall; push Not at hall
      have hsub : H.neighborFinset v ⊆ (H.neighborFinset v ∩ A_0) ∪
          (Finset.Icc 1 ℓ).biUnion (fun i => H.neighborFinset v ∩ A_i i) := by
        intro u hu
        have huA : u ∈ A := by
          rcases hH_bip.2 v u ((SimpleGraph.mem_neighborFinset _ _ _).mp hu) with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h (Finset.disjoint_right.mp hH_bip.1 hv)
          · exact h
        rcases hA_cover u huA with hA0 | ⟨i, hi, hAi⟩
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, hA0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_inter.mpr ⟨hu, hAi⟩⟩)
      have hcard_le : H.degree v ≤ (H.neighborFinset v ∩ A_0).card +
          ∑ i ∈ Finset.Icc 1 ℓ, (H.neighborFinset v ∩ A_i i).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      have hsum_lt : ∑ i ∈ Finset.Icc 1 ℓ, (H.neighborFinset v ∩ A_i i).card ≤ ℓ * r := by
        calc _ ≤ ∑ _i ∈ Finset.Icc 1 ℓ, r := Finset.sum_le_sum (fun i hi => le_of_lt (hall i hi))
          _ = (Finset.Icc 1 ℓ).card * r := by rw [Finset.sum_const, smul_eq_mul]
          _ = ℓ * r := by rw [Nat.card_Icc]; simp
      rw [hH_degB v hv] at hcard_le
      have heq : 2 * ℓ * r = 2 * (ℓ * r) := by ring
      omega
  -- Split into Case 1 (`|B_0| ≥ |B| / 2`) vs Case 2 (`∃ i ∈ [1, ℓ], |B_i| ≥ |B| / (2 ℓ)`)!
  let B_0 : Finset V := B.filter (fun v => d_B / 2 ≤ (H.neighborFinset v ∩ A_0).card)
  by_cases hCase1 : B.card ≤ 2 * B_0.card
  · -- **CASE 1:** `|B_0| ≥ |B| / 2`, every `v ∈ B_0` has `≥ d_B / 2` neighbors in `A_0`, and `|A_0| ≤ |A| ≤ |B| ≤ 2 |B_0|`!
    have hB0_ne : B_0.Nonempty := Finset.card_pos.mp (by have := Finset.card_pos.mpr hB_ne; omega)
    have hA0_card : A_0.card ≤ 2 * B_0.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (hAB_le.trans hCase1)
    have hdB2_ge : 200 ≤ d_B / 2 := by
      have : 2 * ℓ * r + 2 ≤ d_B := hdB_ge_2ℓr
      have hr_big : 10 ^ 96 ≤ r := by
        dsimp [r]
        have : 1 ≤ k ^ 3 := by nlinarith
        nlinarith
      have hℓr : 2 * r ≤ 2 * ℓ * r := by
        calc 2 * r = 2 * 1 * r := by ring
          _ ≤ 2 * ℓ * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hℓ_pos)
      omega
    obtain ⟨A', B'', hA'sub, hB''sub, hB''ne, hA'leB'', hdegB''⟩ :=
      subsample_left_for_bireg H A_0 B_0 hB0_ne hA0_card (d_B / 2) hdB2_ge
        (fun v hv => (Finset.mem_filter.mp hv).2)
    let δ₁ : ℕ := (d_B / 2) / 8
    have hdisj' : Disjoint A' B'' :=
      hH_bip.1.mono (hA'sub.trans (Finset.filter_subset _ _)) (hB''sub.trans (Finset.filter_subset _ _))
    obtain ⟨H', _, hH'_le, hH'_bip, hH'_degB⟩ := bipartite_trim_right_deg H A' B'' hdisj' δ₁ hdegB''
    have hδ1_pos : 1 ≤ δ₁ := by dsimp [δ₁]; omega
    have hA'ne : A'.Nonempty := by
      obtain ⟨v₀, hv0⟩ := hB''ne
      have hpos : 0 < (H'.neighborFinset v₀).card := by rw [SimpleGraph.card_neighborFinset_eq_degree, hH'_degB v₀ hv0]; omega
      obtain ⟨u₀, hu0⟩ := Finset.card_pos.mp hpos
      rcases hH'_bip.2 v₀ u₀ ((SimpleGraph.mem_neighborFinset _ _ _).mp hu0) with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h (Finset.disjoint_right.mp hH'_bip.1 hv0)
      · exact ⟨u₀, h⟩
    -- `H'` is `(2 ^ t₀, δ₁)`-almost-biregular (since `t_seq 0 = t₀` and `d_{H'}(u) ≤ 2^{t₀} ≤ 2^{t₀} * D'` since `D' ≥ δ₁ ≥ 1`)!
    have htseq0 : t_seq 0 = t₀ := by dsimp [t_seq]; simp
    have hbr : IsAlmostBiregular H' A' B'' ((2 : ℝ) ^ t₀) δ₁ := by
      refine ⟨hH'_bip, hA'ne, hB''ne, hA'leB'', hH'_degB, ?_⟩
      intro u hu
      have h1 : (H'.degree u : ℝ) ≤ (2 : ℝ) ^ t₀ := by
        have hle := (SimpleGraph.degree_le_of_le hH'_le).trans (Finset.mem_filter.mp (hA'sub hu)).2
        rw [htseq0] at hle; exact_mod_cast hle
      have hD'_ge1 : (1 : ℝ) ≤ (δ₁ : ℝ) * (B''.card : ℝ) / (A'.card : ℝ) := by
        have hA'pos : (0 : ℝ) < (A'.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA'ne
        rw [le_div_iff₀ hA'pos]
        have hδ1_r : (1 : ℝ) ≤ (δ₁ : ℝ) := by exact_mod_cast hδ1_pos
        have hAB_r : (A'.card : ℝ) ≤ (B''.card : ℝ) := by exact_mod_cast hA'leB''
        nlinarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) t₀]
    -- Check `10^42 * k * (log₂(2 * 2^t₀) + 2)^(3/2) ≤ δ₁`!
    have hlogL : Real.log (2 * (2 : ℝ) ^ t₀) / Real.log 2 + 2 = (t₀ : ℝ) + 3 := by
      have h2t : 2 * (2 : ℝ) ^ t₀ = (2 : ℝ) ^ (t₀ + 1) := by rw [pow_succ, mul_comm]
      rw [h2t, Real.log_pow, mul_div_cancel_right₀ _ (ne_of_gt hlog2_pos)]
      push_cast; ring
    have hcond : (10 ^ 42 : ℝ) * (k : ℝ) * (Real.log (2 * (2 : ℝ) ^ t₀) / Real.log 2 + 2) ^ (3 / 2 : ℝ) ≤ (δ₁ : ℝ) := by
      rw [hlogL]
      have hsq : ((10 ^ 42 : ℝ) * (k : ℝ) * ((t₀ : ℝ) + 3) ^ (3 / 2 : ℝ)) ^ 2 ≤ ((δ₁ : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (((t₀ : ℝ) + 3) ^ (3 / 2 : ℝ)), ← Real.rpow_mul (by positivity)]
        norm_num
        have ht0_ub : (t₀ : ℝ) + 3 ≤ 2 * (r : ℝ) * Real.sqrt L_ll := by
          have h1 : (t₀ : ℝ) < (r : ℝ) * Real.sqrt L_ll + 1 := Nat.ceil_lt_add_one (by positivity)
          have h2 : (10 : ℝ) ≤ (r : ℝ) * Real.sqrt L_ll := by
            have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
            have : (100 : ℝ) ≤ L_ll := by linarith [hLll_ge30]
            have : (10 : ℝ) ≤ Real.sqrt L_ll := by
              calc (10 : ℝ) = Real.sqrt 100 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
                _ ≤ Real.sqrt L_ll := Real.sqrt_le_sqrt this
            nlinarith
          linarith
        have ht0_cube : ((t₀ : ℝ) + 3) ^ 3 ≤ 8 * (r : ℝ) ^ 3 * (L_ll * Real.sqrt L_ll) := by
          have h1 := pow_le_pow_left₀ (by positivity) ht0_ub 3
          have h2 : (2 * (r : ℝ) * Real.sqrt L_ll) ^ 3 = 8 * (r : ℝ) ^ 3 * (Real.sqrt L_ll ^ 2 * Real.sqrt L_ll) := by ring
          rw [h2, Real.sq_sqrt (le_of_lt hLll_pos)] at h1; exact h1
        have hδ1_lb : (r : ℝ) ^ 2 * L_ll ≤ (δ₁ : ℝ) := by
          have h1 : 30 * (r : ℝ) ^ 2 * L_ll - 1 < (d_B : ℝ) := Nat.sub_one_lt_floor _
          have h2 : d_B ≤ 16 * δ₁ + 15 := by dsimp [δ₁]; omega
          have h3 : (d_B : ℝ) ≤ 16 * (δ₁ : ℝ) + 15 := by exact_mod_cast h2
          have h4 : (100 : ℝ) ≤ (r : ℝ) ^ 2 * L_ll := by
            have : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
              have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
              nlinarith
            have : (100 : ℝ) ≤ L_ll := by linarith [hLll_ge30]
            nlinarith
          linarith
        have hδ1_sq : (r : ℝ) ^ 4 * L_ll ^ 2 ≤ (δ₁ : ℝ) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hδ1_lb 2
          have : ((r : ℝ) ^ 2 * L_ll) ^ 2 = (r : ℝ) ^ 4 * L_ll ^ 2 := by ring
          linarith
        have hcoeff : ((10 ^ 42 : ℝ) ^ 2 * (k : ℝ) ^ 2) * (8 * (r : ℝ) ^ 3) ≤ (r : ℝ) ^ 4 := by
          have hr_big : (10 ^ 96 : ℝ) * (k : ℝ) ^ 3 ≤ (r : ℝ) := by
            have : 10 ^ 96 * k ^ 3 ≤ r := by dsimp [r]; nlinarith
            exact_mod_cast this
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hr3_nn : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
          have h1 : ((10 ^ 42 : ℝ) ^ 2 * (k : ℝ) ^ 2) * 8 ≤ (10 ^ 96 : ℝ) * (k : ℝ) ^ 3 := by
            have : (10 ^ 42 : ℝ) ^ 2 * 8 ≤ (10 ^ 96 : ℝ) := by norm_num
            nlinarith [sq_nonneg (k : ℝ)]
          nlinarith
        have hL_cmp : L_ll * Real.sqrt L_ll ≤ L_ll ^ 2 := by
          have hsqrt_le : Real.sqrt L_ll ≤ L_ll := by
            have h1 : (1 : ℝ) ≤ L_ll := by linarith [hLll_ge30]
            have h2 : Real.sqrt L_ll ^ 2 ≤ L_ll ^ 2 := by rw [Real.sq_sqrt (le_of_lt hLll_pos)]; nlinarith
            exact le_of_sq_le_sq h2 (le_of_lt hLll_pos)
          nlinarith
        have hstep1 : ((10 ^ 42 : ℝ) ^ 2 * (k : ℝ) ^ 2) * ((t₀ : ℝ) + 3) ^ 3 ≤
            ((10 ^ 42 : ℝ) ^ 2 * (k : ℝ) ^ 2) * (8 * (r : ℝ) ^ 3 * (L_ll * Real.sqrt L_ll)) :=
          mul_le_mul_of_nonneg_left ht0_cube (by positivity)
        have hstep2 : ((10 ^ 42 : ℝ) ^ 2 * (k : ℝ) ^ 2) * (8 * (r : ℝ) ^ 3 * (L_ll * Real.sqrt L_ll)) ≤
            (r : ℝ) ^ 4 * (L_ll * Real.sqrt L_ll) := by
          have hnn : 0 ≤ L_ll * Real.sqrt L_ll := by positivity
          have : ((10 ^ 42 : ℝ) ^ 2 * (k : ℝ) ^ 2) * (8 * (r : ℝ) ^ 3 * (L_ll * Real.sqrt L_ll)) =
              (((10 ^ 42 : ℝ) ^ 2 * (k : ℝ) ^ 2) * (8 * (r : ℝ) ^ 3)) * (L_ll * Real.sqrt L_ll) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hcoeff hnn
        have hstep3 : (r : ℝ) ^ 4 * (L_ll * Real.sqrt L_ll) ≤ (r : ℝ) ^ 4 * L_ll ^ 2 :=
          mul_le_mul_of_nonneg_left hL_cmp (by positivity)
        linarith
      exact le_of_sq_le_sq hsq (Nat.cast_nonneg _)
    exact (almost_bireg_to_regular H' A' B'' ((2 : ℝ) ^ t₀) δ₁ k (one_le_pow₀ (by norm_num)) hk hbr hcond).mono
      (hH'_le.trans hH_le_G)
  · -- **CASE 2:** `|B \ B_0| > |B| / 2`, so by pigeonhole ∃ `i ∈ Icc 1 ℓ` with `|B_i| ≥ |B| / (2 ℓ)`!
    push Not at hCase1
    let B_i : ℕ → Finset V := fun i => B.filter (fun v => r ≤ (H.neighborFinset v ∩ A_i i).card)
    have hex_i : ∃ i ∈ Finset.Icc 1 ℓ, B.card ≤ 2 * ℓ * (B_i i).card := by
      by_contra hall; push Not at hall
      have hsub : B \ B_0 ⊆ (Finset.Icc 1 ℓ).biUnion B_i := by
        intro v hv
        have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
        have hvnot : v ∉ B_0 := (Finset.mem_sdiff.mp hv).2
        rcases hv_split v hvB with h0 | ⟨i, hi, hri⟩
        · exact absurd (Finset.mem_filter.mpr ⟨hvB, h0⟩) hvnot
        · exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hvB, hri⟩⟩
      have hcard_sdiff : B.card < 2 * (B \ B_0).card := by
        have hsub0 : B_0 ⊆ B := Finset.filter_subset _ _
        have := Finset.card_sdiff_add_card_eq_card hsub0
        omega
      have hsum_lt : 2 * ℓ * (B \ B_0).card < ℓ * B.card := by
        have h1 : (B \ B_0).card ≤ ∑ i ∈ Finset.Icc 1 ℓ, (B_i i).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        calc 2 * ℓ * (B \ B_0).card
            ≤ ∑ i ∈ Finset.Icc 1 ℓ, 2 * ℓ * (B_i i).card := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ h1
          _ < ∑ _i ∈ Finset.Icc 1 ℓ, B.card :=
              Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hℓ_pos⟩⟩ (fun i hi => hall i hi)
          _ = ℓ * B.card := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
      nlinarith
    obtain ⟨i, hiI, hBi_ge⟩ := hex_i
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hiI).1
    have hBi_ne : (B_i i).Nonempty := Finset.card_pos.mp (by
      have hBpos := Finset.card_pos.mpr hB_ne
      by_contra h0
      have hc0 : (B_i i).card = 0 := by omega
      rw [hc0, mul_zero] at hBi_ge; omega)
    have hdisj_i : Disjoint (A_i i) (B_i i) :=
      hH_bip.1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    obtain ⟨H', _, hH'_le, hH'_bip, hH'_degB⟩ :=
      bipartite_trim_right_deg H (A_i i) (B_i i) hdisj_i r (fun v hv => (Finset.mem_filter.mp hv).2)
    have hAi_ne : (A_i i).Nonempty := by
      obtain ⟨v₀, hv0⟩ := hBi_ne
      have hpos : 0 < (H'.neighborFinset v₀).card := by rw [SimpleGraph.card_neighborFinset_eq_degree, hH'_degB v₀ hv0]; omega
      obtain ⟨u₀, hu0⟩ := Finset.card_pos.mp hpos
      rcases hH'_bip.2 v₀ u₀ ((SimpleGraph.mem_neighborFinset _ _ _).mp hu0) with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h (Finset.disjoint_right.mp hH'_bip.1 hv0)
      · exact ⟨u₀, h⟩
    -- Apply `key_lemma_cor` to `H'` on `(A_i i, B_i i)` with `t := t_seq i` and `s := t - t / (6 * r)`!
    let t : ℕ := t_seq i
    let s : ℕ := t - t / (6 * r)
    have ht_ge_t0 : t₀ ≤ t := by
      have := ht_mono 0 i (Nat.zero_le i)
      simpa [t_seq] using this
    have ht_ge_6r : 6 * r ≤ t := by
      have h1 : (6 : ℝ) * (r : ℝ) ≤ (t₀ : ℝ) := by
        have hsqrt : (6 : ℝ) ≤ Real.sqrt L_ll := by
          have : (36 : ℝ) ≤ L_ll := by linarith [hLll_ge30]
          calc (6 : ℝ) = Real.sqrt 36 := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            _ ≤ Real.sqrt L_ll := Real.sqrt_le_sqrt this
        nlinarith
      have : 6 * r ≤ t₀ := by exact_mod_cast h1
      omega
    have hs_ge1 : 1 ≤ s := by
      dsimp [s]
      have hdiv_lt : t / (6 * r) < t := Nat.div_lt_self (by omega) (by omega)
      omega
    have hs_lt_t : s < t := by
      dsimp [s]
      have : 1 ≤ t / (6 * r) := Nat.div_pos ht_ge_6r (by omega)
      omega
    have hgap : 6 * r * (t - s) ≤ t := by
      have hsub : t - s = t / (6 * r) := by dsimp [s]; omega
      rw [hsub]; exact Nat.mul_div_le t (6 * r)
    have hH'_degA : ∀ u ∈ A_i i, H'.degree u ≤ 2 ^ t := fun u hu =>
      (SimpleGraph.degree_le_of_le hH'_le).trans (Finset.mem_filter.mp hu).2.2
    -- Prove `C_k * 2^s * |A_i i| ≤ e(H')`!
    -- From `e(H) = d_B * |B| ≥ ∑_{u ∈ A_i i} d_H(u) ≥ |A_i i| * 2^(t_seq (i-1))` and `e(H') = r * |B_i i| ≥ r * |B| / (2 ℓ)`:
    -- `e(H') ≥ |A_i i| * 2^(t_seq (i-1)) * r / (2 * ℓ * d_B)`, so we just need `C_k * (2 * ℓ * d_B / r) * 2^s ≤ 2^(t_seq (i-1))`!
    have hH'_edges : 4 * (2 * k + 1) ^ 2 * (2 : ℝ) ^ s * ((A_i i).card : ℝ) ≤ (H'.edgeFinset.card : ℝ) := by
      have hH_E : H.edgeFinset.card = d_B * B.card := by
        have h1 := bipartite_sum_degrees_right H hH_bip
        have h2 : ∑ v ∈ B, H.degree v = B.card * d_B := by
          rw [Finset.sum_congr rfl (fun v hv => hH_degB v hv), Finset.sum_const, smul_eq_mul]
        rw [← h1, h2, mul_comm]
      have hH'_E : H'.edgeFinset.card = r * (B_i i).card := by
        have h1 := bipartite_sum_degrees_right H' hH'_bip
        have h2 : ∑ v ∈ B_i i, H'.degree v = (B_i i).card * r := by
          rw [Finset.sum_congr rfl (fun v hv => hH'_degB v hv), Finset.sum_const, smul_eq_mul]
        rw [← h1, h2, mul_comm]
      have hAi_lb : (A_i i).card * 2 ^ (t_seq (i - 1)) ≤ H.edgeFinset.card := by
        rw [← bipartite_sum_degrees_left H hH_bip]
        calc (A_i i).card * 2 ^ (t_seq (i - 1))
            = ∑ _u ∈ A_i i, 2 ^ (t_seq (i - 1)) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ u ∈ A_i i, H.degree u := Finset.sum_le_sum (fun u hu => le_of_lt (Finset.mem_filter.mp hu).2.1)
          _ ≤ ∑ u ∈ A, H.degree u := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      -- Show `2 * ℓ * d_B * (4 * (2 k + 1)^2) ≤ r * 2^(t_seq (i - 1) - s)`!
      have hts_diff : Real.sqrt L_ll / 16 ≤ ((t_seq (i - 1) : ℝ) - (s : ℝ)) := by
        have ht_lt : (t : ℝ) < (t₀ : ℝ) / q_step ^ i + 1 := Nat.ceil_lt_add_one (by positivity)
        have hti1_ge : (t₀ : ℝ) / q_step ^ (i - 1) ≤ (t_seq (i - 1) : ℝ) := Nat.le_ceil _
        have hqpow : q_step ^ i = q_step ^ (i - 1) * q_step := by
          conv_lhs => rw [← Nat.sub_add_cancel hi1, pow_succ]
        have hti1_eq : (t₀ : ℝ) / q_step ^ (i - 1) = ((t₀ : ℝ) / q_step ^ i) * q_step := by
          rw [hqpow]; field_simp
        have hti1_lb : (t : ℝ) * q_step - 1 ≤ (t_seq (i - 1) : ℝ) := by nlinarith
        have hs_ub : (s : ℝ) ≤ (t : ℝ) - (t : ℝ) / (6 * (r : ℝ)) + 1 := by
          have h1 : t < 6 * r * (t / (6 * r) + 1) := Nat.lt_mul_div_succ t (by omega)
          have h2 : (t : ℝ) < 6 * (r : ℝ) * (((t / (6 * r) : ℕ) : ℝ) + 1) := by exact_mod_cast h1
          have h3 : (t : ℝ) / (6 * (r : ℝ)) - 1 < ((t / (6 * r) : ℕ) : ℝ) := by
            rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]; linarith
          have hs_eq : (s : ℝ) = (t : ℝ) - ((t / (6 * r) : ℕ) : ℝ) := Nat.cast_sub (Nat.div_le_self _ _)
          linarith
        have hdiff_ge : (t : ℝ) / (15 * (r : ℝ)) - 2 ≤ (t_seq (i - 1) : ℝ) - (s : ℝ) := by
          dsimp [q_step] at hti1_lb
          have : (t : ℝ) * (1 - 1 / (10 * (r : ℝ))) - ((t : ℝ) - (t : ℝ) / (6 * (r : ℝ))) =
              (t : ℝ) / (15 * (r : ℝ)) := by field_simp; ring
          linarith
        have ht_r : (r : ℝ) * Real.sqrt L_ll ≤ (t : ℝ) := by
          have : (t₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge_t0
          linarith
        have hdiv_ge : Real.sqrt L_ll / 15 ≤ (t : ℝ) / (15 * (r : ℝ)) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        have hsqrt_big : 1000 ≤ Real.sqrt L_ll := by
          have : (1000 ^ 2 : ℝ) ≤ L_ll := by norm_num; linarith [hLll_ge30]
          calc (1000 : ℝ) = Real.sqrt (1000 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt L_ll := Real.sqrt_le_sqrt this
        linarith
      have hs_le_ti1 : s ≤ t_seq (i - 1) := by
        have hsqrt_pos : 0 < Real.sqrt L_ll := Real.sqrt_pos.mpr hLll_pos
        have : (s : ℝ) ≤ (t_seq (i - 1) : ℝ) := by linarith
        exact_mod_cast this
      -- Bound `4 * (2 k + 1)^2 * (2 * ℓ * d_B) ≤ r * 2^(t_seq (i - 1) - s)`:
      have hfactor_le : C_k * (2 * (ℓ : ℝ) * (d_B : ℝ)) ≤ (r : ℝ) * (2 : ℝ) ^ (t_seq (i - 1) - s) := by
        have hℓ_ub : (ℓ : ℝ) ≤ 11 * (r : ℝ) * L_ll := by
          have h1 : (ℓ : ℝ) < 10 * (r : ℝ) * L_ll + 1 := Nat.ceil_lt_add_one (by positivity)
          have h2 : (1 : ℝ) ≤ (r : ℝ) * L_ll := by
            have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
            have : (1 : ℝ) ≤ L_ll := by linarith [hLll_ge30]
            nlinarith
          linarith
        have hdB_ub : (d_B : ℝ) ≤ 30 * (r : ℝ) ^ 2 * L_ll := Nat.floor_le (by positivity)
        have hlhs_ub : C_k * (2 * (ℓ : ℝ) * (d_B : ℝ)) ≤ (r : ℝ) * (L_ll ^ 3) := by
          have h1 : 2 * (ℓ : ℝ) * (d_B : ℝ) ≤ 660 * (r : ℝ) ^ 3 * L_ll ^ 2 := by
            have hmul := mul_le_mul hℓ_ub hdB_ub (Nat.cast_nonneg _) (by positivity)
            nlinarith
          have h2 : C_k * (660 * (r : ℝ) ^ 2) ≤ L_ll := by
            have hL1 : 10 ^ 10 * (1000 * C_k * (r : ℝ) ^ 2) ≤ L_ll := by
              have hsq1 : (10 ^ 10 * (1000 * C_k * (r : ℝ) ^ 2)) ≤ (10 ^ 10 * (1000 * C_k * (r : ℝ) ^ 2)) ^ 2 := by
                have hge1 : 1 ≤ 10 ^ 10 * (1000 * C_k * (r : ℝ) ^ 2) := by
                  have : (1 : ℝ) ≤ C_k := by
                    dsimp [C_k]
                    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                    nlinarith only [hk0]
                  have : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
                    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
                    nlinarith
                  nlinarith
                nlinarith
              dsimp [L_min] at hLll_ge; linarith
            have : 0 ≤ C_k * (r : ℝ) ^ 2 := by dsimp [C_k]; positivity
            linarith
          have h3 : C_k * (2 * (ℓ : ℝ) * (d_B : ℝ)) ≤ C_k * (660 * (r : ℝ) ^ 3 * L_ll ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by dsimp [C_k]; positivity)
          have h4 : C_k * (660 * (r : ℝ) ^ 3 * L_ll ^ 2) = (C_k * (660 * (r : ℝ) ^ 2)) * ((r : ℝ) * L_ll ^ 2) := by ring
          have h5 : (C_k * (660 * (r : ℝ) ^ 2)) * ((r : ℝ) * L_ll ^ 2) ≤ L_ll * ((r : ℝ) * L_ll ^ 2) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
          linarith
        -- Show `L_ll ^ 3 ≤ 2 ^ (t_seq (i - 1) - s)` using `t_seq (i - 1) - s ≥ √L_ll / 16`!
        -- In fact, `2 ^ m ≥ (1 + 1)^m ≥ m^7 / 7!`? Even simpler: `Real.exp x ≥ x^7 / 7!` for `x = (log 2) * (√L_ll / 16)`!
        have hL3_le : L_ll ^ 3 ≤ (2 : ℝ) ^ (t_seq (i - 1) - s) := by
          let m : ℕ := t_seq (i - 1) - s
          have hm_ge : Real.sqrt L_ll / 16 ≤ (m : ℝ) := by
            dsimp [m]; rw [Nat.cast_sub hs_le_ti1]; exact hts_diff
          have hx_ge : Real.sqrt L_ll / 32 ≤ (m : ℝ) * Real.log 2 := by
            have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := log_two_ge_half
            have hsq_nn : 0 ≤ Real.sqrt L_ll := Real.sqrt_nonneg _
            nlinarith only [hm_ge, hlog2_ge, hsq_nn]
          have hmlog_nn : (0 : ℝ) ≤ (m : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hlog2_pos)
          have hfac7_pos : (0 : ℝ) < (Nat.factorial 7 : ℝ) := by norm_num [Nat.factorial]
          have hexp_ge : ((Real.sqrt L_ll / 32) ^ 7 / (Nat.factorial 7 : ℝ)) ≤ Real.exp ((m : ℝ) * Real.log 2) := by
            have h1 := Real.sum_le_exp_of_nonneg hmlog_nn 8
            have h2 : (((m : ℝ) * Real.log 2) ^ 7 / (Nat.factorial 7 : ℝ)) ≤
                ∑ j ∈ Finset.range 8, ((m : ℝ) * Real.log 2) ^ j / (Nat.factorial j : ℝ) :=
              Finset.single_le_sum (f := fun j => ((m : ℝ) * Real.log 2) ^ j / (Nat.factorial j : ℝ))
                (fun j _ => div_nonneg (pow_nonneg hmlog_nn j) (Nat.cast_nonneg _)) (Finset.mem_range.mpr (by omega))
            have h3 : (Real.sqrt L_ll / 32) ^ 7 ≤ ((m : ℝ) * Real.log 2) ^ 7 :=
              pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) hx_ge 7
            have h4 : (Real.sqrt L_ll / 32) ^ 7 / (Nat.factorial 7 : ℝ) ≤
                ((m : ℝ) * Real.log 2) ^ 7 / (Nat.factorial 7 : ℝ) :=
              div_le_div_of_nonneg_right h3 (le_of_lt hfac7_pos)
            linarith only [h1, h2, h4]
          have hexp_eq : Real.exp ((m : ℝ) * Real.log 2) = (2 : ℝ) ^ m := by
            rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
          have hL3_cmp : L_ll ^ 3 ≤ (Real.sqrt L_ll / 32) ^ 7 / (Nat.factorial 7 : ℝ) := by
            have hpow7 : (Real.sqrt L_ll) ^ 7 = L_ll ^ 3 * Real.sqrt L_ll := by
              have hsq : Real.sqrt L_ll ^ 2 = L_ll := Real.sq_sqrt (le_of_lt hLll_pos)
              calc Real.sqrt L_ll ^ 7 = (Real.sqrt L_ll ^ 2) ^ 3 * Real.sqrt L_ll := by ring
                _ = L_ll ^ 3 * Real.sqrt L_ll := by rw [hsq]
            have hsqrt_big : (32 : ℝ) ^ 7 * (Nat.factorial 7 : ℝ) ≤ Real.sqrt L_ll := by
              have hconst : ((32 : ℝ) ^ 7 * (Nat.factorial 7 : ℝ)) ^ 2 ≤ 10 ^ 30 := by
                norm_num [Nat.factorial]
              have hsq2 : ((32 : ℝ) ^ 7 * (Nat.factorial 7 : ℝ)) ^ 2 ≤ (Real.sqrt L_ll) ^ 2 := by
                rw [Real.sq_sqrt (le_of_lt hLll_pos)]; linarith only [hconst, hLll_ge30]
              exact le_of_sq_le_sq hsq2 (Real.sqrt_nonneg _)
            have hden_pos : (0 : ℝ) < (32 : ℝ) ^ 7 * (Nat.factorial 7 : ℝ) := mul_pos (by norm_num) hfac7_pos
            rw [div_pow, hpow7, div_div, le_div_iff₀ hden_pos]
            exact mul_le_mul_of_nonneg_left hsqrt_big (pow_nonneg (le_of_lt hLll_pos) 3)
          linarith only [hL3_cmp, hexp_ge, hexp_eq]
        exact hlhs_ub.trans (mul_le_mul_of_nonneg_left hL3_le (Nat.cast_nonneg _))
      -- Combine `hAi_lb`, `hH_E`, `hBi_ge`, `hH'_E`, and `hfactor_le`!
      have hpow_split : (2 : ℝ) ^ (t_seq (i - 1)) = (2 : ℝ) ^ s * (2 : ℝ) ^ (t_seq (i - 1) - s) := by
        rw [← pow_add, Nat.add_sub_cancel' hs_le_ti1]
      have hAi_r : ((A_i i).card : ℝ) * (2 : ℝ) ^ (t_seq (i - 1)) ≤ (d_B : ℝ) * (B.card : ℝ) := by
        have hAi_nat : (A_i i).card * 2 ^ (t_seq (i - 1)) ≤ d_B * B.card := by rwa [hH_E] at hAi_lb
        exact_mod_cast hAi_nat
      have hBi_r : (B.card : ℝ) ≤ 2 * (ℓ : ℝ) * ((B_i i).card : ℝ) := by exact_mod_cast hBi_ge
      have hH'_E_r : (H'.edgeFinset.card : ℝ) = (r : ℝ) * ((B_i i).card : ℝ) := by exact_mod_cast hH'_E
      have hchain : C_k * (2 : ℝ) ^ s * ((A_i i).card : ℝ) * (2 * (ℓ : ℝ) * (d_B : ℝ)) ≤
          (r : ℝ) * (d_B : ℝ) * (B.card : ℝ) := by
        calc C_k * (2 : ℝ) ^ s * ((A_i i).card : ℝ) * (2 * (ℓ : ℝ) * (d_B : ℝ))
            = (C_k * (2 * (ℓ : ℝ) * (d_B : ℝ))) * ((2 : ℝ) ^ s * ((A_i i).card : ℝ)) := by ring
          _ ≤ ((r : ℝ) * (2 : ℝ) ^ (t_seq (i - 1) - s)) * ((2 : ℝ) ^ s * ((A_i i).card : ℝ)) :=
              mul_le_mul_of_nonneg_right hfactor_le (by positivity)
          _ = (r : ℝ) * (((A_i i).card : ℝ) * (2 : ℝ) ^ (t_seq (i - 1))) := by rw [hpow_split]; ring
          _ ≤ (r : ℝ) * ((d_B : ℝ) * (B.card : ℝ)) := mul_le_mul_of_nonneg_left hAi_r (Nat.cast_nonneg _)
          _ = (r : ℝ) * (d_B : ℝ) * (B.card : ℝ) := by ring
      have hchain2 : (r : ℝ) * (d_B : ℝ) * (B.card : ℝ) ≤
          (H'.edgeFinset.card : ℝ) * (2 * (ℓ : ℝ) * (d_B : ℝ)) := by
        rw [hH'_E_r]
        have h1 := mul_le_mul_of_nonneg_left hBi_r (show (0 : ℝ) ≤ (r : ℝ) * (d_B : ℝ) by positivity)
        linarith
      have hpos_den : 0 < 2 * (ℓ : ℝ) * (d_B : ℝ) := by
        have hℓ_r : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ_pos
        have hdB_r : (0 : ℝ) < (d_B : ℝ) := by exact_mod_cast (by omega : 0 < d_B)
        positivity
      have hfin : C_k * (2 : ℝ) ^ s * ((A_i i).card : ℝ) ≤ (H'.edgeFinset.card : ℝ) :=
        le_of_mul_le_mul_right (hchain.trans hchain2) hpos_den
      simpa [C_k] using hfin
    exact (key_lemma_cor H' (A_i i) (B_i i) hH'_bip hAi_ne hBi_ne k r s t hk hr_ge hs_ge1 hs_lt_t
      hgap hH'_degB hH'_degA hH'_edges).mono (hH'_le.trans hH_le_G)

end JSP000176
