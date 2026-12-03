import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import JSPProofs.JSP000176_AFK

/-!
# JSP-000176 Module 2 — Finite-Product Chernoff, CJMM Near-Regularization, & Janzer–Sudakov Engine

Self-contained probabilistic & graph-regularization engine for **Erdős Problem #182 (`JSP-000176`)**:
- **Section 1:** Elementary finite-product Bernoulli distributions (`bernWt`) and MGF Chernoff
  tail bounds (`bern_chernoff_upper_tail`, `bern_chernoff_lower`) using pure finite sums.
- **Section 2:** CJMM Constant-Diff Near-Regularization (`[CJMM24]` Section 2:
  `cjmm_one_step`, `cjmm_min_close_to_max`, `cjmm_constant_diff`, and
  `regular_subgraph_in_almost_regular`).
- **Section 3:** Janzer–Sudakov Regularization Engine (`[JS23]` Sections 3–5:
  `large_degrees_force_Kkk`, `clean_large_codegrees`, `find_nearly_reg_subgraph`,
  `almost_bireg_to_almost_reg`, `random_regularization`, `iterated_key_lemma`,
  `small_codeg_almost_reg`, `key_lemma_cor`, and `janzer_sudakov_almost_reg`).
-/

namespace JSP000176

open scoped BigOperators

private lemma real_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-! ## Section 1: Finite-Product Bernoulli Distributions & MGF Chernoff Bounds -/

/-- Product Bernoulli weight of subset `S ⊆ Finset.univ` with marginal probabilities `p : α → ℝ`. -/
def bernWt {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ) (S : Finset α) : ℝ :=
  (∏ a ∈ S, p a) * (∏ a ∈ Finset.univ \ S, (1 - p a))

lemma bernWt_nonneg {α : Type*} [Fintype α] [DecidableEq α] {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) (S : Finset α) : 0 ≤ bernWt p S := by
  unfold bernWt
  exact mul_nonneg (Finset.prod_nonneg (fun a _ => (hp a).1))
    (Finset.prod_nonneg (fun a _ => by linarith [(hp a).2]))

/-- Master product identity for finite Bernoulli product weights:
for any `g h : α → ℝ`,
`∑ S : Finset α, bernWt p S * (∏ a ∈ S, g a) * (∏ a ∈ univ \ S, h a) = ∏ a : α, (p a * g a + (1 - p a) * h a)`. -/
lemma sum_bernWt_mul_prod {α : Type*} [Fintype α] [DecidableEq α]
    (p g h : α → ℝ) :
    ∑ S : Finset α, bernWt p S * ((∏ a ∈ S, g a) * (∏ a ∈ Finset.univ \ S, h a)) =
      ∏ a : α, (p a * g a + (1 - p a) * h a) := by
  -- Rewrite as `∑ S ∈ Finset.univ.powerset, (∏ a ∈ S, p a * g a) * (∏ a ∈ univ \ S, (1 - p a) * h a)`
  -- and apply `Finset.prod_add`!
  have h1 : ∀ S : Finset α,
      bernWt p S * ((∏ a ∈ S, g a) * (∏ a ∈ Finset.univ \ S, h a)) =
        (∏ a ∈ S, p a * g a) * (∏ a ∈ Finset.univ \ S, (1 - p a) * h a) := by
    intro S
    unfold bernWt
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  simp_rw [h1]
  rw [show (Finset.univ : Finset (Finset α)) = (Finset.univ : Finset α).powerset by ext S; simp]
  exact (Finset.prod_add (fun a => p a * g a) (fun a => (1 - p a) * h a) Finset.univ).symm

lemma sum_bernWt_eq_one {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ) :
    ∑ S : Finset α, bernWt p S = 1 := by
  have h := sum_bernWt_mul_prod p (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one] at h
  rw [h]
  refine Finset.prod_eq_one (fun a _ => by ring)

/-- Expectation of `∏ a ∈ T, (if a ∈ S then g a else h a)` under `bernWt p`. -/
lemma sum_bernWt_subset_prod {α : Type*} [Fintype α] [DecidableEq α]
    (p g h : α → ℝ) (T : Finset α) :
    ∑ S : Finset α, bernWt p S * (∏ a ∈ T, if a ∈ S then g a else h a) =
      ∏ a ∈ T, (p a * g a + (1 - p a) * h a) := by
  let g' : α → ℝ := fun a => if a ∈ T then g a else 1
  let h' : α → ℝ := fun a => if a ∈ T then h a else 1
  have hterm : ∀ S : Finset α,
      (∏ a ∈ T, if a ∈ S then g a else h a) = (∏ a ∈ S, g' a) * (∏ a ∈ Finset.univ \ S, h' a) := by
    intro S
    have h1 : ∏ a ∈ S, g' a = ∏ a ∈ T ∩ S, g a := by
      dsimp [g']
      rw [← Finset.prod_filter]
      congr 1; ext a; simp [and_comm]
    have h2 : ∏ a ∈ Finset.univ \ S, h' a = ∏ a ∈ T \ S, h a := by
      dsimp [h']
      rw [← Finset.prod_filter]
      congr 1; ext a; simp [and_comm]
    rw [h1, h2]
    have hpart : T = (T ∩ S) ∪ (T \ S) := by
      ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (T ∩ S) (T \ S) := Finset.disjoint_left.mpr (fun a h1' h2' =>
      (Finset.mem_sdiff.mp h2').2 (Finset.mem_inter.mp h1').2)
    conv_lhs => rw [hpart]
    rw [Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl (fun a ha => by simp only [(Finset.mem_inter.mp ha).2, ↓reduceIte])
    · refine Finset.prod_congr rfl (fun a ha => by simp only [(Finset.mem_sdiff.mp ha).2, ↓reduceIte])
  simp_rw [hterm]
  rw [sum_bernWt_mul_prod p g' h']
  have hrhs : ∀ a : α, p a * g' a + (1 - p a) * h' a = if a ∈ T then p a * g a + (1 - p a) * h a else 1 := by
    intro a; dsimp [g', h']; split_ifs <;> ring
  simp_rw [hrhs]
  rw [← Finset.prod_filter]
  congr 1; ext a; simp

/-- Probability of `T ⊆ S` under `bernWt p`. -/
lemma sum_bernWt_subset {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (T : Finset α) :
    ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => T ⊆ S), bernWt p S = ∏ a ∈ T, p a := by
  have h := sum_bernWt_subset_prod p (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) T
  have hind : ∀ S : Finset α,
      (∏ a ∈ T, if a ∈ S then (1 : ℝ) else 0) = if T ⊆ S then 1 else 0 := by
    intro S
    split_ifs with hsub
    · exact Finset.prod_eq_one (fun a ha => by simp only [hsub ha, ↓reduceIte])
    · rw [Finset.not_subset] at hsub
      rcases hsub with ⟨a, haT, haS⟩
      exact Finset.prod_eq_zero haT (by simp only [haS, ↓reduceIte])
  simp_rw [hind] at h
  rw [show (∑ S : Finset α, bernWt p S * if T ⊆ S then (1 : ℝ) else 0) =
      ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => T ⊆ S), bernWt p S by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)] at h
  rw [h]; refine Finset.prod_congr rfl (fun a _ => by ring)

/-- Probability of `Disjoint T S` under `bernWt p`. -/
lemma sum_bernWt_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (T : Finset α) :
    ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => Disjoint T S), bernWt p S =
      ∏ a ∈ T, (1 - p a) := by
  have h := sum_bernWt_subset_prod p (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) T
  have hind : ∀ S : Finset α,
      (∏ a ∈ T, if a ∈ S then (0 : ℝ) else 1) = if Disjoint T S then 1 else 0 := by
    intro S
    split_ifs with hdisj
    · exact Finset.prod_eq_one (fun a ha => by simp only [Finset.disjoint_left.mp hdisj ha, ↓reduceIte])
    · rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨a, haT, haS⟩
      exact Finset.prod_eq_zero haT (by simp only [haS, ↓reduceIte])
  simp_rw [hind] at h
  rw [show (∑ S : Finset α, bernWt p S * if Disjoint T S then (1 : ℝ) else 0) =
      ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => Disjoint T S), bernWt p S by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)] at h
  rw [h]; refine Finset.prod_congr rfl (fun a _ => by ring)

/-- Expectation of `(S ∩ T).card` under `bernWt p`. -/
lemma sum_bernWt_card_inter {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (T : Finset α) :
    ∑ S : Finset α, bernWt p S * ((S ∩ T).card : ℝ) = ∑ a ∈ T, p a := by
  have hcard : ∀ S : Finset α, ((S ∩ T).card : ℝ) = ∑ a ∈ T, if a ∈ S then (1 : ℝ) else 0 := by
    intro S
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext a; simp [and_comm]
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have h1 := sum_bernWt_subset p {a}
  have h2 : ∑ S : Finset α, bernWt p S * (if a ∈ S then (1 : ℝ) else 0) =
      ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => ({a} : Finset α) ⊆ S), bernWt p S := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun S _ => by simp)
  rw [h2, h1, Finset.prod_singleton]

/-- Elementary exponential bounds for MGF Chernoff:
1. `e^x ≤ 1 + x + x^2` for `0 ≤ x ≤ 1/2` (from `e^x ≤ (1 - x)⁻¹`? Even cleaner: `e^x ≤ 1 / (1 - x)` from `1 - x ≤ e^{-x}`!).
2. `e^{-x} ≤ 1 - x + x^2 / 2` for `0 ≤ x` (from `1 + x + x^2 / 2 ≤ e^x`). -/
lemma exp_le_one_add_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  have hmul : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg x)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpoly : 1 ≤ (1 - x) * (1 + x + x ^ 2) + x ^ 3 := by ring_nf; linarith
  -- Even simpler: `(1 - x)(1 + x + x^2) = 1 - x^3`, wait `1 - x^3 < 1`! Instead use `1 - x + x^2/2`?
  -- Check: `Real.exp_bound` for `n = 3` gives `|e^x - (1 + x + x^2/2)| ≤ |x|^3 * 4 / 6`!
  have hbd := Real.exp_bound (x := x) (n := 3) (by rw [abs_of_nonneg hx0]; linarith) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hbd
  simp only [Nat.factorial, pow_zero, pow_one, div_one, zero_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat] at hbd
  rw [abs_of_nonneg hx0] at hbd
  have hle := (abs_le.mp hbd).2
  norm_num at hle
  nlinarith

lemma exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx0 : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h1 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have := Real.sum_le_exp_of_nonneg hx0 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at this
    simp only [Nat.factorial, pow_zero, pow_one, div_one, zero_add, Nat.cast_one, Nat.cast_mul] at this
    linarith
  have hprod : 1 ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by
    have : (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) = 1 + x ^ 4 / 4 := by ring
    rw [this]; linarith [show (0 : ℝ) ≤ x ^ 4 / 4 by positivity]
  have hnn : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  have hmul : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul2 : (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) ≤ (1 - x + x ^ 2 / 2) * Real.exp x :=
    mul_le_mul_of_nonneg_left h1 hnn
  have hpos : 0 < Real.exp x := Real.exp_pos x
  nlinarith

/-- **Finite-Product Binomial MGF Upper Tail Chernoff Bound:**
If `0 ≤ p a ≤ q ≤ 1` for all `a ∈ T` (`q ≥ 0`), `μ := q * T.card`, `0 < δ ≤ 1`, and `0 ≤ s`, then
`P(|S ∩ T| ≥ (1 + δ) μ + s) ≤ exp (-δ^2 μ / 4 - δ s / 2)`. -/
lemma bern_chernoff_upper_tail {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) (T : Finset α)
    {q δ s : ℝ} (hq : ∀ a ∈ T, p a ≤ q) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (_hs0 : 0 ≤ s) :
    ∑ S ∈ (Finset.univ : Finset (Finset α)).filter
      (fun S => (1 + δ) * (q * (T.card : ℝ)) + s ≤ ((S ∩ T).card : ℝ)), bernWt p S ≤
      Real.exp (-(δ ^ 2 * (q * (T.card : ℝ)) / 4) - δ * s / 2) := by
  let t : ℝ := δ / 2
  have ht0 : 0 < t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 / 2 := by dsimp [t]; linarith
  let θ : ℝ := (1 + δ) * (q * (T.card : ℝ)) + s
  -- Step 1: Markov's inequality on `exp (t * |S ∩ T|)`:
  have hmarkov : Real.exp (t * θ) *
      (∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => θ ≤ ((S ∩ T).card : ℝ)), bernWt p S) ≤
      ∑ S : Finset α, bernWt p S * Real.exp (t * ((S ∩ T).card : ℝ)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => θ ≤ ((S ∩ T).card : ℝ)),
              bernWt p S * Real.exp (t * ((S ∩ T).card : ℝ)) := by
            refine Finset.sum_le_sum (fun S hS => ?_)
            have hle : θ ≤ ((S ∩ T).card : ℝ) := (Finset.mem_filter.mp hS).2
            have hexp : Real.exp (t * θ) ≤ Real.exp (t * ((S ∩ T).card : ℝ)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle (le_of_lt ht0))
            have hwt := bernWt_nonneg hp S
            nlinarith
      _ ≤ ∑ S : Finset α, bernWt p S * Real.exp (t * ((S ∩ T).card : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun S _ _ => mul_nonneg (bernWt_nonneg hp S) (Real.exp_nonneg _))
  -- Step 2: Exact MGF `∑ S, bernWt p S * exp (t * |S ∩ T|) = ∏ a ∈ T, (p a * exp t + (1 - p a))`!
  have hmgf : ∑ S : Finset α, bernWt p S * Real.exp (t * ((S ∩ T).card : ℝ)) =
      ∏ a ∈ T, (p a * Real.exp t + (1 - p a)) := by
    have hprod : ∀ S : Finset α,
        Real.exp (t * ((S ∩ T).card : ℝ)) = ∏ a ∈ T, if a ∈ S then Real.exp t else 1 := by
      intro S
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← Real.exp_nat_mul]
      congr 1
      have hcard : (T.filter (· ∈ S)).card = (S ∩ T).card := by
        congr 1; ext a; simp [and_comm]
      rw [hcard]; ring
    simp_rw [hprod]
    have h := sum_bernWt_subset_prod p (fun _ => Real.exp t) (fun _ => (1 : ℝ)) T
    simp only [mul_one] at h; exact h
  -- Step 3: Bound each factor `1 + p a * (e^t - 1) ≤ exp (q * (t + t^2))`!
  have hfactor : ∏ a ∈ T, (p a * Real.exp t + (1 - p a)) ≤ Real.exp ((q * (T.card : ℝ)) * (t + t ^ 2)) := by
    have hexp_t : Real.exp t - 1 ≤ t + t ^ 2 := by linarith [exp_le_one_add_add_sq (le_of_lt ht0) ht1]
    have hexp_ge0 : 0 ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    calc ∏ a ∈ T, (p a * Real.exp t + (1 - p a))
        ≤ ∏ _a ∈ T, Real.exp (q * (t + t ^ 2)) := by
          refine real_prod_le_prod _ _ _ ?_ ?_
          · intro a _; have hpa := hp a; have := Real.exp_nonneg t; nlinarith
          intro a ha
          have hpa_le : p a * (Real.exp t - 1) ≤ q * (t + t ^ 2) :=
            mul_le_mul (hq a ha) hexp_t hexp_ge0 (le_trans (hp a).1 (hq a ha))
          have h1 : p a * Real.exp t + (1 - p a) = 1 + p a * (Real.exp t - 1) := by ring
          rw [h1]
          exact le_trans (by linarith) (Real.add_one_le_exp (q * (t + t ^ 2)))
      _ = Real.exp (∑ _a ∈ T, q * (t + t ^ 2)) := (Real.exp_sum T _).symm
      _ = Real.exp ((q * (T.card : ℝ)) * (t + t ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; congr 1; ring
  -- Step 4: Divide by `exp (t * θ)`!
  rw [hmgf] at hmarkov
  have hcomb : Real.exp (t * θ) *
      (∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => θ ≤ ((S ∩ T).card : ℝ)), bernWt p S) ≤
      Real.exp ((q * (T.card : ℝ)) * (t + t ^ 2)) := le_trans hmarkov hfactor
  have hpos : 0 < Real.exp (t * θ) := Real.exp_pos _
  have hdiv : ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => θ ≤ ((S ∩ T).card : ℝ)), bernWt p S ≤
      Real.exp ((q * (T.card : ℝ)) * (t + t ^ 2) - t * θ) := by
    rw [Real.exp_sub, le_div_iff₀ hpos]; linarith
  have hexp_eq : (q * (T.card : ℝ)) * (t + t ^ 2) - t * θ = -(δ ^ 2 * (q * (T.card : ℝ)) / 4) - δ * s / 2 := by
    dsimp [t, θ]; ring
  rwa [hexp_eq] at hdiv

/-- **Finite-Product Binomial MGF Lower Tail Chernoff Bound:**
If `q ≤ p a` for all `a ∈ T` (`0 ≤ q`), `μ := q * T.card`, and `0 < δ ≤ 1`, then
`P(|S ∩ T| ≤ (1 - δ) μ) ≤ exp (-δ^2 μ / 4)`. -/
lemma bern_chernoff_lower {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) (T : Finset α)
    {q δ : ℝ} (hq0 : 0 ≤ q) (hq : ∀ a ∈ T, q ≤ p a) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑ S ∈ (Finset.univ : Finset (Finset α)).filter
      (fun S => ((S ∩ T).card : ℝ) ≤ (1 - δ) * (q * (T.card : ℝ))), bernWt p S ≤
      Real.exp (-(δ ^ 2 * (q * (T.card : ℝ)) / 4)) := by
  let t : ℝ := δ / 2
  have ht0 : 0 < t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 / 2 := by dsimp [t]; linarith
  let θ : ℝ := (1 - δ) * (q * (T.card : ℝ))
  have hmarkov : Real.exp (-t * θ) *
      (∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => ((S ∩ T).card : ℝ) ≤ θ), bernWt p S) ≤
      ∑ S : Finset α, bernWt p S * Real.exp (-t * ((S ∩ T).card : ℝ)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => ((S ∩ T).card : ℝ) ≤ θ),
              bernWt p S * Real.exp (-t * ((S ∩ T).card : ℝ)) := by
            refine Finset.sum_le_sum (fun S hS => ?_)
            have hle : ((S ∩ T).card : ℝ) ≤ θ := (Finset.mem_filter.mp hS).2
            have hexp : Real.exp (-t * θ) ≤ Real.exp (-t * ((S ∩ T).card : ℝ)) :=
              Real.exp_le_exp.mpr (by nlinarith)
            nlinarith [bernWt_nonneg hp S]
      _ ≤ ∑ S : Finset α, bernWt p S * Real.exp (-t * ((S ∩ T).card : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun S _ _ => mul_nonneg (bernWt_nonneg hp S) (Real.exp_nonneg _))
  have hmgf : ∑ S : Finset α, bernWt p S * Real.exp (-t * ((S ∩ T).card : ℝ)) =
      ∏ a ∈ T, (p a * Real.exp (-t) + (1 - p a)) := by
    have hprod : ∀ S : Finset α,
        Real.exp (-t * ((S ∩ T).card : ℝ)) = ∏ a ∈ T, if a ∈ S then Real.exp (-t) else 1 := by
      intro S
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← Real.exp_nat_mul]
      congr 1
      have hcard : (T.filter (· ∈ S)).card = (S ∩ T).card := by congr 1; ext a; simp [and_comm]
      rw [hcard]; ring
    simp_rw [hprod]
    have h := sum_bernWt_subset_prod p (fun _ => Real.exp (-t)) (fun _ => (1 : ℝ)) T
    simp only [mul_one] at h; exact h
  have hfactor : ∏ a ∈ T, (p a * Real.exp (-t) + (1 - p a)) ≤ Real.exp (-(q * (T.card : ℝ)) * (t - t ^ 2 / 2)) := by
    have hexp_t : Real.exp (-t) - 1 ≤ -(t - t ^ 2 / 2) := by linarith [exp_neg_le_one_sub_add_half_sq (le_of_lt ht0)]
    have hpos_coef : 0 ≤ t - t ^ 2 / 2 := by nlinarith
    calc ∏ a ∈ T, (p a * Real.exp (-t) + (1 - p a))
        ≤ ∏ _a ∈ T, Real.exp (-(q * (t - t ^ 2 / 2))) := by
          refine real_prod_le_prod _ _ _ ?_ ?_
          · intro a _; have hpa := hp a; have := Real.exp_nonneg (-t); nlinarith
          intro a ha
          have h1 : p a * Real.exp (-t) + (1 - p a) = 1 + p a * (Real.exp (-t) - 1) := by ring
          rw [h1]
          have h2 : p a * (Real.exp (-t) - 1) ≤ -(q * (t - t ^ 2 / 2)) := by
            have ha0 := (hp a).1
            have hqa := hq a ha
            nlinarith
          exact le_trans (by linarith) (Real.add_one_le_exp (-(q * (t - t ^ 2 / 2))))
      _ = Real.exp (∑ _a ∈ T, -(q * (t - t ^ 2 / 2))) := (Real.exp_sum T _).symm
      _ = Real.exp (-(q * (T.card : ℝ)) * (t - t ^ 2 / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; congr 1; ring
  rw [hmgf] at hmarkov
  have hcomb := le_trans hmarkov hfactor
  have hpos : 0 < Real.exp (-t * θ) := Real.exp_pos _
  have hdiv : ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => ((S ∩ T).card : ℝ) ≤ θ), bernWt p S ≤
      Real.exp (-(q * (T.card : ℝ)) * (t - t ^ 2 / 2) - (-t * θ)) := by
    rw [Real.exp_sub, le_div_iff₀ hpos]; linarith
  have hle_exp : -(q * (T.card : ℝ)) * (t - t ^ 2 / 2) - (-t * θ) ≤ -(δ ^ 2 * (q * (T.card : ℝ)) / 4) := by
    have hqT : 0 ≤ q * (T.card : ℝ) := mul_nonneg hq0 (Nat.cast_nonneg _)
    have hdiff : (-(δ ^ 2 * (q * (T.card : ℝ)) / 4)) - (-(q * (T.card : ℝ)) * (t - t ^ 2 / 2) - (-t * θ)) =
        (δ ^ 2 / 8) * (q * (T.card : ℝ)) := by dsimp [t, θ]; ring
    nlinarith
  exact hdiv.trans (Real.exp_le_exp.mpr hle_exp)

/-- **Block-Product Expectation Identity:**
If `B : ι → Finset α` are pairwise disjoint across `T : Finset ι`, and `q i := 1 - ∏ a ∈ B i, (1 - p a)`,
then for any `g h : ι → ℝ`,
`∑ S, bernWt p S * ∏ i ∈ T, (if (S ∩ B i).Nonempty then g i else h i) = ∏ i ∈ T, (q i * g i + (1 - q i) * h i)`. -/
lemma sum_bernWt_block_prod {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (p : α → ℝ) (T : Finset ι) (B : ι → Finset α)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (B i) (B j))
    (g h : ι → ℝ) :
    ∑ S : Finset α, bernWt p S * (∏ i ∈ T, if (S ∩ B i).Nonempty then g i else h i) =
      ∏ i ∈ T, ((1 - ∏ a ∈ B i, (1 - p a)) * g i + (∏ a ∈ B i, (1 - p a)) * h i) := by
  classical
  -- Rewrite `if (S ∩ B i).Nonempty then g i else h i = g i + (h i - g i) * (if Disjoint (B i) S then 1 else 0)`!
  have hrew : ∀ S : Finset α, ∀ i : ι,
      (if (S ∩ B i).Nonempty then g i else h i) =
        g i + (h i - g i) * (∏ a ∈ B i, if a ∈ S then (0 : ℝ) else 1) := by
    intro S i
    by_cases hne : (S ∩ B i).Nonempty
    · simp only [hne, ↓reduceIte]
      rcases hne with ⟨a, ha⟩
      rcases Finset.mem_inter.mp ha with ⟨haS, haB⟩
      have h0 : (∏ b ∈ B i, if b ∈ S then (0 : ℝ) else 1) = 0 :=
        Finset.prod_eq_zero haB (by simp only [haS, ↓reduceIte])
      rw [h0]; ring
    · simp only [hne, ↓reduceIte]
      have h1 : (∏ b ∈ B i, if b ∈ S then (0 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one (fun b hb => by
          have hbS : b ∉ S := fun hbS => hne ⟨b, Finset.mem_inter.mpr ⟨hbS, hb⟩⟩
          simp only [hbS, ↓reduceIte])
      rw [h1]; ring
  simp_rw [hrew]
  -- Expand the product `∏ i ∈ T, (g i + (h i - g i) * ∏ a ∈ B i, ...)` via `Finset.prod_add`!
  have hexp : ∀ S : Finset α,
      (∏ i ∈ T, (g i + (h i - g i) * (∏ a ∈ B i, if a ∈ S then (0 : ℝ) else 1))) =
        ∑ U ∈ T.powerset, (∏ i ∈ U, g i) * (∏ i ∈ T \ U, (h i - g i)) *
          (∏ a ∈ (T \ U).biUnion B, if a ∈ S then (0 : ℝ) else 1) := by
    intro S
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl (fun U _ => ?_)
    have hUsub : T \ U ⊆ T := Finset.sdiff_subset
    rw [Finset.prod_mul_distrib]
    have hbiU : (∏ i ∈ T \ U, ∏ a ∈ B i, if a ∈ S then (0 : ℝ) else 1) =
        ∏ a ∈ (T \ U).biUnion B, if a ∈ S then (0 : ℝ) else 1 := by
      rw [Finset.prod_biUnion]
      intro i hi j hj hij
      exact hdisj i (hUsub hi) j (hUsub hj) hij
    rw [hbiU]; ring
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ U ∈ T.powerset,
      (∑ S : Finset α, bernWt p S * ((∏ i ∈ U, g i) * (∏ i ∈ T \ U, (h i - g i)) *
          (∏ a ∈ (T \ U).biUnion B, if a ∈ S then (0 : ℝ) else 1))) =
        (∏ i ∈ U, g i) * (∏ i ∈ T \ U, ((h i - g i) * ∏ a ∈ B i, (1 - p a))) := by
    intro U _
    have hUsub : T \ U ⊆ T := Finset.sdiff_subset
    have hpull : ∀ S : Finset α,
        bernWt p S * ((∏ i ∈ U, g i) * (∏ i ∈ T \ U, (h i - g i)) *
          (∏ a ∈ (T \ U).biUnion B, if a ∈ S then (0 : ℝ) else 1)) =
        ((∏ i ∈ U, g i) * (∏ i ∈ T \ U, (h i - g i))) *
          (bernWt p S * (∏ a ∈ (T \ U).biUnion B, if a ∈ S then (0 : ℝ) else 1)) := fun _ => by ring
    simp_rw [hpull, ← Finset.mul_sum]
    rw [sum_bernWt_subset_prod p (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) ((T \ U).biUnion B)]
    have hsimp : (∏ a ∈ (T \ U).biUnion B, (p a * 0 + (1 - p a) * 1)) = ∏ i ∈ T \ U, ∏ a ∈ B i, (1 - p a) := by
      have h1 : ∀ a : α, p a * 0 + (1 - p a) * 1 = 1 - p a := fun _ => by ring
      simp_rw [h1]
      rw [Finset.prod_biUnion (fun i hi j hj hij => hdisj i (hUsub hi) j (hUsub hj) hij)]
    rw [hsimp, Finset.prod_mul_distrib]; ring
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.prod_add]
  refine Finset.prod_congr rfl (fun i _ => by ring)

/-- **Block-Product MGF Upper Tail Chernoff Bound:**
If `B : ι → Finset α` are pairwise disjoint on `T`, `q i := 1 - ∏ a ∈ B i, (1 - p a) ≤ q_hi` for `i ∈ T`,
`0 < δ ≤ 1`, `0 ≤ s`, then
`P(|{i ∈ T | (S ∩ B i).Nonempty}| ≥ (1 + δ) * (q_hi * T.card) + s) ≤ exp (-δ^2 * q_hi * T.card / 4 - δ * s / 2)`. -/
lemma bern_block_chernoff_upper_tail {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) (T : Finset ι) (B : ι → Finset α)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (B i) (B j))
    {q_hi δ s : ℝ} (hq : ∀ i ∈ T, 1 - ∏ a ∈ B i, (1 - p a) ≤ q_hi)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (_hs0 : 0 ≤ s) :
    ∑ S ∈ (Finset.univ : Finset (Finset α)).filter
      (fun S => (1 + δ) * (q_hi * (T.card : ℝ)) + s ≤ ((T.filter (fun i => (S ∩ B i).Nonempty)).card : ℝ)),
      bernWt p S ≤
      Real.exp (-(δ ^ 2 * (q_hi * (T.card : ℝ)) / 4) - δ * s / 2) := by
  let t : ℝ := δ / 2
  have ht0 : 0 < t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 / 2 := by dsimp [t]; linarith
  let θ : ℝ := (1 + δ) * (q_hi * (T.card : ℝ)) + s
  let cnt (S : Finset α) : ℕ := (T.filter (fun i => (S ∩ B i).Nonempty)).card
  have hmarkov : Real.exp (t * θ) *
      (∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => θ ≤ (cnt S : ℝ)), bernWt p S) ≤
      ∑ S : Finset α, bernWt p S * Real.exp (t * (cnt S : ℝ)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => θ ≤ (cnt S : ℝ)),
              bernWt p S * Real.exp (t * (cnt S : ℝ)) := by
            refine Finset.sum_le_sum (fun S hS => ?_)
            have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hS).2 (le_of_lt ht0))
            nlinarith [bernWt_nonneg hp S]
      _ ≤ ∑ S : Finset α, bernWt p S * Real.exp (t * (cnt S : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun S _ _ => mul_nonneg (bernWt_nonneg hp S) (Real.exp_nonneg _))
  have hmgf : ∑ S : Finset α, bernWt p S * Real.exp (t * (cnt S : ℝ)) =
      ∏ i ∈ T, ((1 - ∏ a ∈ B i, (1 - p a)) * Real.exp t + (∏ a ∈ B i, (1 - p a))) := by
    have hprod : ∀ S : Finset α,
        Real.exp (t * (cnt S : ℝ)) = ∏ i ∈ T, if (S ∩ B i).Nonempty then Real.exp t else 1 := by
      intro S
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← Real.exp_nat_mul]
      congr 1; ring
    simp_rw [hprod]
    have h := sum_bernWt_block_prod p T B hdisj (fun _ => Real.exp t) (fun _ => (1 : ℝ))
    simp only [mul_one] at h; exact h
  have hq_nn : ∀ i : ι, 0 ≤ 1 - ∏ a ∈ B i, (1 - p a) ∧ 0 ≤ ∏ a ∈ B i, (1 - p a) := by
    intro i
    have h1 : 0 ≤ ∏ a ∈ B i, (1 - p a) := Finset.prod_nonneg (fun a _ => by linarith [(hp a).2])
    have h2 : ∏ a ∈ B i, (1 - p a) ≤ 1 := by
      calc ∏ a ∈ B i, (1 - p a) ≤ ∏ _a ∈ B i, (1 : ℝ) :=
            real_prod_le_prod _ _ _ (fun a _ => by linarith [(hp a).2]) (fun a _ => by linarith [(hp a).1])
        _ = 1 := Finset.prod_const_one
    exact ⟨by linarith, h1⟩
  have hfactor : ∏ i ∈ T, ((1 - ∏ a ∈ B i, (1 - p a)) * Real.exp t + (∏ a ∈ B i, (1 - p a))) ≤
      Real.exp ((q_hi * (T.card : ℝ)) * (t + t ^ 2)) := by
    have hexp_t : Real.exp t - 1 ≤ t + t ^ 2 := by linarith [exp_le_one_add_add_sq (le_of_lt ht0) ht1]
    have hexp_ge0 : 0 ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    calc _ ≤ ∏ _i ∈ T, Real.exp (q_hi * (t + t ^ 2)) := by
          refine real_prod_le_prod _ _ _ ?_ ?_
          · intro i _; have := hq_nn i; have := Real.exp_nonneg t; nlinarith
          intro i hi
          have hqi_le : (1 - ∏ a ∈ B i, (1 - p a)) * (Real.exp t - 1) ≤ q_hi * (t + t ^ 2) :=
            mul_le_mul (hq i hi) hexp_t hexp_ge0 (le_trans (hq_nn i).1 (hq i hi))
          have h1 : (1 - ∏ a ∈ B i, (1 - p a)) * Real.exp t + ∏ a ∈ B i, (1 - p a) =
              1 + (1 - ∏ a ∈ B i, (1 - p a)) * (Real.exp t - 1) := by ring
          rw [h1]; exact le_trans (by linarith) (Real.add_one_le_exp _)
      _ = Real.exp (∑ _i ∈ T, q_hi * (t + t ^ 2)) := (Real.exp_sum T _).symm
      _ = Real.exp ((q_hi * (T.card : ℝ)) * (t + t ^ 2)) := by rw [Finset.sum_const, nsmul_eq_mul]; congr 1; ring
  rw [hmgf] at hmarkov
  have hcomb := le_trans hmarkov hfactor
  have hdiv : ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => θ ≤ (cnt S : ℝ)), bernWt p S ≤
      Real.exp ((q_hi * (T.card : ℝ)) * (t + t ^ 2) - t * θ) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]; linarith
  have hexp_eq : (q_hi * (T.card : ℝ)) * (t + t ^ 2) - t * θ = -(δ ^ 2 * (q_hi * (T.card : ℝ)) / 4) - δ * s / 2 := by
    dsimp [t, θ]; ring
  rwa [hexp_eq] at hdiv

/-- **Block-Product MGF Lower Tail Chernoff Bound:**
If `B : ι → Finset α` are pairwise disjoint on `T`, `0 ≤ q_lo ≤ 1 - ∏ a ∈ B i, (1 - p a)` for `i ∈ T`,
and `0 < δ ≤ 1`, then
`P(|{i ∈ T | (S ∩ B i).Nonempty}| ≤ (1 - δ) * (q_lo * T.card)) ≤ exp (-δ^2 * q_lo * T.card / 4)`. -/
lemma bern_block_chernoff_lower {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1) (T : Finset ι) (B : ι → Finset α)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (B i) (B j))
    {q_lo δ : ℝ} (hq0 : 0 ≤ q_lo) (hq : ∀ i ∈ T, q_lo ≤ 1 - ∏ a ∈ B i, (1 - p a))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑ S ∈ (Finset.univ : Finset (Finset α)).filter
      (fun S => ((T.filter (fun i => (S ∩ B i).Nonempty)).card : ℝ) ≤ (1 - δ) * (q_lo * (T.card : ℝ))),
      bernWt p S ≤
      Real.exp (-(δ ^ 2 * (q_lo * (T.card : ℝ)) / 4)) := by
  let t : ℝ := δ / 2
  have ht0 : 0 < t := by dsimp [t]; linarith
  let θ : ℝ := (1 - δ) * (q_lo * (T.card : ℝ))
  let cnt (S : Finset α) : ℕ := (T.filter (fun i => (S ∩ B i).Nonempty)).card
  have hmarkov : Real.exp (-t * θ) *
      (∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => (cnt S : ℝ) ≤ θ), bernWt p S) ≤
      ∑ S : Finset α, bernWt p S * Real.exp (-t * (cnt S : ℝ)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => (cnt S : ℝ) ≤ θ),
              bernWt p S * Real.exp (-t * (cnt S : ℝ)) := by
            refine Finset.sum_le_sum (fun S hS => ?_)
            have hexp := Real.exp_le_exp.mpr (show -t * θ ≤ -t * (cnt S : ℝ) by nlinarith [(Finset.mem_filter.mp hS).2])
            nlinarith [bernWt_nonneg hp S]
      _ ≤ ∑ S : Finset α, bernWt p S * Real.exp (-t * (cnt S : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun S _ _ => mul_nonneg (bernWt_nonneg hp S) (Real.exp_nonneg _))
  have hmgf : ∑ S : Finset α, bernWt p S * Real.exp (-t * (cnt S : ℝ)) =
      ∏ i ∈ T, ((1 - ∏ a ∈ B i, (1 - p a)) * Real.exp (-t) + (∏ a ∈ B i, (1 - p a))) := by
    have hprod : ∀ S : Finset α,
        Real.exp (-t * (cnt S : ℝ)) = ∏ i ∈ T, if (S ∩ B i).Nonempty then Real.exp (-t) else 1 := by
      intro S
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← Real.exp_nat_mul]
      congr 1; ring
    simp_rw [hprod]
    have h := sum_bernWt_block_prod p T B hdisj (fun _ => Real.exp (-t)) (fun _ => (1 : ℝ))
    simp only [mul_one] at h; exact h
  have hq_nn : ∀ i : ι, 0 ≤ 1 - ∏ a ∈ B i, (1 - p a) ∧ 0 ≤ ∏ a ∈ B i, (1 - p a) := by
    intro i
    have h1 : 0 ≤ ∏ a ∈ B i, (1 - p a) := Finset.prod_nonneg (fun a _ => by linarith [(hp a).2])
    have h2 : ∏ a ∈ B i, (1 - p a) ≤ 1 := by
      calc ∏ a ∈ B i, (1 - p a) ≤ ∏ _a ∈ B i, (1 : ℝ) :=
            real_prod_le_prod _ _ _ (fun a _ => by linarith [(hp a).2]) (fun a _ => by linarith [(hp a).1])
        _ = 1 := Finset.prod_const_one
    exact ⟨by linarith, h1⟩
  have hfactor : ∏ i ∈ T, ((1 - ∏ a ∈ B i, (1 - p a)) * Real.exp (-t) + (∏ a ∈ B i, (1 - p a))) ≤
      Real.exp (-(q_lo * (T.card : ℝ)) * (t - t ^ 2 / 2)) := by
    have hexp_t : Real.exp (-t) - 1 ≤ -(t - t ^ 2 / 2) := by linarith [exp_neg_le_one_sub_add_half_sq (le_of_lt ht0)]
    have hpos_coef : 0 ≤ t - t ^ 2 / 2 := by dsimp [t]; nlinarith
    calc _ ≤ ∏ _i ∈ T, Real.exp (-(q_lo * (t - t ^ 2 / 2))) := by
          refine real_prod_le_prod _ _ _ ?_ ?_
          · intro i _; have := hq_nn i; have := Real.exp_nonneg (-t); nlinarith
          intro i hi
          have h1 : (1 - ∏ a ∈ B i, (1 - p a)) * Real.exp (-t) + ∏ a ∈ B i, (1 - p a) =
              1 + (1 - ∏ a ∈ B i, (1 - p a)) * (Real.exp (-t) - 1) := by ring
          rw [h1]
          have h2 : (1 - ∏ a ∈ B i, (1 - p a)) * (Real.exp (-t) - 1) ≤ -(q_lo * (t - t ^ 2 / 2)) := by
            have := hq i hi; have := (hq_nn i).1; nlinarith
          exact le_trans (by linarith) (Real.add_one_le_exp _)
      _ = Real.exp (∑ _i ∈ T, -(q_lo * (t - t ^ 2 / 2))) := (Real.exp_sum T _).symm
      _ = Real.exp (-(q_lo * (T.card : ℝ)) * (t - t ^ 2 / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]; congr 1; ring
  rw [hmgf] at hmarkov
  have hcomb := le_trans hmarkov hfactor
  have hdiv : ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => (cnt S : ℝ) ≤ θ), bernWt p S ≤
      Real.exp (-(q_lo * (T.card : ℝ)) * (t - t ^ 2 / 2) - (-t * θ)) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]; linarith
  have hle_exp : -(q_lo * (T.card : ℝ)) * (t - t ^ 2 / 2) - (-t * θ) ≤ -(δ ^ 2 * (q_lo * (T.card : ℝ)) / 4) := by
    have hqT : 0 ≤ q_lo * (T.card : ℝ) := mul_nonneg hq0 (Nat.cast_nonneg _)
    have hdiff : (-(δ ^ 2 * (q_lo * (T.card : ℝ)) / 4)) - (-(q_lo * (T.card : ℝ)) * (t - t ^ 2 / 2) - (-t * θ)) =
        (δ ^ 2 / 8) * (q_lo * (T.card : ℝ)) := by dsimp [t, θ]; ring
    nlinarith
  exact hdiv.trans (Real.exp_le_exp.mpr hle_exp)

/-! ## Section 2: CJMM Constant-Diff Near-Regularization (`[CJMM24]` Section 2) -/

/-- Helper: strict Markov bound on a finite Bernoulli product space.
If `X : Finset α → ℝ` is nonnegative and `∑ S, bernWt p S * X S ≤ M`, then
`∑ S ∈ univ.filter (4 * M < X ·), bernWt p S ≤ 1 / 4`. -/
lemma bern_markov_four {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a ∧ p a ≤ 1)
    (X : Finset α → ℝ) (hX0 : ∀ S, 0 ≤ X S) {M : ℝ} (hM0 : 0 ≤ M)
    (hexp : ∑ S : Finset α, bernWt p S * X S ≤ M) :
    ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => 4 * M < X S), bernWt p S ≤ 1 / 4 := by
  by_cases hM : M = 0
  · subst hM
    have h0 : ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => 0 < X S), bernWt p S = 0 := by
      refine Finset.sum_eq_zero (fun S hS => ?_)
      have hXpos : 0 < X S := (Finset.mem_filter.mp hS).2
      have hwt_nn := bernWt_nonneg hp S
      by_contra hwt_ne
      have hwt_pos : 0 < bernWt p S := lt_of_le_of_ne hwt_nn (Ne.symm hwt_ne)
      have hle : bernWt p S * X S ≤ ∑ T : Finset α, bernWt p T * X T :=
        Finset.single_le_sum (fun T _ => mul_nonneg (bernWt_nonneg hp T) (hX0 T)) (Finset.mem_univ S)
      nlinarith
    simp only [mul_zero]; rw [h0]; norm_num
  · have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM)
    have h1 : (4 * M) * (∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => 4 * M < X S), bernWt p S) ≤
        ∑ S : Finset α, bernWt p S * X S := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset α)).filter (fun S => 4 * M < X S), bernWt p S * X S :=
            Finset.sum_le_sum (fun S hS => by
              have hlt := (Finset.mem_filter.mp hS).2
              nlinarith [bernWt_nonneg hp S])
        _ ≤ ∑ S : Finset α, bernWt p S * X S :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun S _ _ => mul_nonneg (bernWt_nonneg hp S) (hX0 S))
    nlinarith

/-- Helper: given any graph `G` and degree cap `D : ℕ`, we can delete at most
`∑ v ∈ W, (G.degree v - D)` edges to obtain a subgraph `G'' ≤ G` with `G''.degree v ≤ D` for all `v ∈ W`. -/
lemma delete_excess_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (D : ℕ) :
    ∃ (G'' : SimpleGraph V) (_ : DecidableRel G''.Adj),
      G'' ≤ G ∧ (∀ v ∈ W, G''.degree v ≤ D) ∧
      (∑ v ∈ W, (G.degree v - G''.degree v)) ≤ 2 * (∑ v ∈ W, (G.degree v - D)) := by
  classical
  -- Induct on `k = ∑ v ∈ W, (G.degree v - D)`: if some `v ∈ W` has `G.degree v > D`, delete one edge at `v`!
  have hmain : ∀ (k : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      H ≤ G → (∑ v ∈ W, (H.degree v - D)) = k →
      ∃ (H' : SimpleGraph V) (_ : DecidableRel H'.Adj),
        H' ≤ H ∧ (∀ v ∈ W, H'.degree v ≤ D) ∧
        (∑ v ∈ W, (H.degree v - H'.degree v)) ≤ 2 * k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro H _ hHG hk
      by_cases hall : ∀ v ∈ W, H.degree v ≤ D
      · exact ⟨H, inferInstance, le_rfl, hall, by simp⟩
      · push Not at hall
        rcases hall with ⟨u, huW, hu_gt⟩
        have hpos : 0 < H.degree u := by omega
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have huw : H.Adj u w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
        let H₁ : SimpleGraph V := H.deleteEdges {s(u, w)}
        have hH1_le : H₁ ≤ H := SimpleGraph.deleteEdges_le _
        have hdeg_step : ∀ x : V,
            H₁.degree x = if x = u ∨ x = w then H.degree x - 1 else H.degree x := by
          intro x
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          by_cases hxu : x = u
          · subst hxu; simp only [true_or, ↓reduceIte]
            have heq : H₁.neighborFinset x = (H.neighborFinset x).erase w := by
              ext y; simp only [H₁, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
                Set.mem_singleton_iff, Finset.mem_erase, Sym2.eq_iff]
              constructor
              · rintro ⟨hadj, hne⟩; exact ⟨fun h => hne (by subst h; simp), hadj⟩
              · rintro ⟨hne, hadj⟩; refine ⟨hadj, fun h => ?_⟩
                rcases h with ⟨_, h⟩ | ⟨h, _⟩
                · exact hne h
                · subst h; exact H.loopless.irrefl _ huw
            rw [heq, Finset.card_erase_of_mem hw]
          · by_cases hxw : x = w
            · subst hxw; simp only [or_true, ↓reduceIte]
              have heq : H₁.neighborFinset x = (H.neighborFinset x).erase u := by
                ext y; simp only [H₁, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
                  Set.mem_singleton_iff, Finset.mem_erase, Sym2.eq_iff]
                constructor
                · rintro ⟨hadj, hne⟩; exact ⟨fun h => hne (by subst h; simp), hadj⟩
                · rintro ⟨hne, hadj⟩; refine ⟨hadj, fun h => ?_⟩
                  rcases h with ⟨h, _⟩ | ⟨_, h⟩
                  · exact hxu h
                  · exact hne h
              rw [heq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset H x u).mpr (H.symm.symm _ _ huw))]
            · have hnot : ¬ (x = u ∨ x = w) := by tauto
              simp only [hnot, ↓reduceIte]
              congr 1; ext y; simp only [H₁, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
                Set.mem_singleton_iff, Sym2.eq_iff, and_iff_left_iff_imp]
              intro _; rintro (⟨h, _⟩ | ⟨h, _⟩)
              · exact hxu h
              · exact hxw h
        have hsum_lt : ∑ v ∈ W, (H₁.degree v - D) < k := by
          rw [← hk]
          refine Finset.sum_lt_sum (fun v _ => by
            have := SimpleGraph.degree_le_of_le hH1_le (v := v); omega)
            ⟨u, huW, by rw [hdeg_step u]; simp only [true_or, ↓reduceIte]; omega⟩
        obtain ⟨H', _, hH'1, hH'D, hH'diff⟩ := ih (∑ v ∈ W, (H₁.degree v - D)) hsum_lt H₁ (le_trans hH1_le hHG) rfl
        have hstep_diff : ∑ v ∈ W, (H.degree v - H₁.degree v) ≤ 2 := by
          have hle : ∀ v ∈ W, H.degree v - H₁.degree v ≤ if v = u then 1 else if v = w then 1 else 0 := by
            intro v _
            rw [hdeg_step v]
            by_cases h1 : v = u
            · simp only [h1, true_or, ↓reduceIte]; omega
            · by_cases h2 : v = w
              · simp only [h1, ↓reduceIte]; simp only [h2, or_true, ↓reduceIte]; omega
              · simp only [h1, h2, or_self, ↓reduceIte]; omega
          calc ∑ v ∈ W, (H.degree v - H₁.degree v)
              ≤ ∑ v ∈ W, (if v = u then 1 else if v = w then 1 else 0) := Finset.sum_le_sum hle
            _ ≤ (∑ v ∈ W, if v = u then 1 else 0) + (∑ v ∈ W, if v = w then 1 else 0) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_le_sum (fun v _ => by split_ifs <;> omega)
            _ ≤ 1 + 1 := by
                have h1 : (∑ v ∈ W, if v = u then 1 else 0) ≤ 1 := by
                  rw [Finset.sum_ite_eq']; simp only [huW, ↓reduceIte]; exact le_rfl
                have h2 : (∑ v ∈ W, if v = w then 1 else 0) ≤ 1 := by
                  rw [Finset.sum_ite_eq']; split_ifs <;> omega
                omega
            _ = 2 := by norm_num
        refine ⟨H', inferInstance, le_trans hH'1 hH1_le, hH'D, ?_⟩
        have htri : ∑ v ∈ W, (H.degree v - H'.degree v) ≤
            (∑ v ∈ W, (H.degree v - H₁.degree v)) + (∑ v ∈ W, (H₁.degree v - H'.degree v)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum (fun v _ => by
            have h1 := SimpleGraph.degree_le_of_le hH1_le (v := v)
            have h2 := SimpleGraph.degree_le_of_le hH'1 (v := v)
            omega)
        omega
  exact hmain (∑ v ∈ W, (G.degree v - D)) G le_rfl rfl

set_option maxHeartbeats 1200000 in
/-- **CJMM One-Step Near-Regularization Lemma (`[CJMM24]` Lemma 2.2):**
Given `0 < ε ≤ 1/100`, `10^6 ≤ ε * d`, `(1 + 10 * ε) * d ≤ Δ`, a nonempty vertex set `W`,
a graph `G` supported on `W`, and a correction function `f : V → ℕ` with
`d ≤ d_G(v) + f(v) ≤ Δ` for all `v ∈ W`, there exist a subset `W'' ⊆ W`, a subgraph `G'' ≤ G`
supported on `W''`, and a correction function `f'' : V → ℕ` such that:
1. `|W''| ≥ (1 - 4 * ε) * |W|`
2. `∑ v ∈ W'', f'' v ≤ ∑ v ∈ W, f v + |W| * exp (-ε * d / 1000)`
3. `(1 - 5/4 * ε) * d ≤ d_{G''}(v) + f''(v) ≤ (1 - 7/4 * ε) * Δ` for all `v ∈ W''`. -/
lemma cjmm_one_step {V : Type*} [Fintype V] [DecidableEq V]
    (W : Finset V) (_hWne : W.Nonempty)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG_supp : ∀ u v, G.Adj u v → u ∈ W ∧ v ∈ W)
    (f : V → ℕ) (ε d Δ : ℝ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (hεd : (10 ^ 6 : ℝ) ≤ ε * d)
    (hΔ_ge : (1 + 10 * ε) * d ≤ Δ)
    (hdeg : ∀ v ∈ W, d ≤ (G.degree v + f v : ℝ) ∧ (G.degree v + f v : ℝ) ≤ Δ) :
    ∃ (W'' : Finset V) (G'' : SimpleGraph V) (_ : DecidableRel G''.Adj) (f'' : V → ℕ),
      W'' ⊆ W ∧ G'' ≤ G ∧ (∀ u v, G''.Adj u v → u ∈ W'' ∧ v ∈ W'') ∧
      (1 - 4 * ε) * (W.card : ℝ) ≤ (W''.card : ℝ) ∧
      ((∑ v ∈ W'', f'' v : ℕ) : ℝ) ≤ ((∑ v ∈ W, f v : ℕ) : ℝ) + (W.card : ℝ) * Real.exp (-(ε * d / 1000)) ∧
      ∀ v ∈ W'', (1 - 5 / 4 * ε) * d ≤ (G''.degree v + f'' v : ℝ) ∧
                 (G''.degree v + f'' v : ℝ) ≤ (1 - 7 / 4 * ε) * Δ := by
  classical
  have hd_pos : 0 < d := by nlinarith
  have hΔ_pos : 0 < Δ := by nlinarith
  let γ : ℝ := Δ / d - 1
  have hγ_ge : 10 * ε ≤ γ := by
    dsimp [γ]; rw [le_sub_iff_add_le, le_div_iff₀ hd_pos]; linarith
  have hΔ_eq : Δ = (1 + γ) * d := by dsimp [γ]; field_simp [ne_of_gt hd_pos]; ring
  let U_L : Finset V := W.filter (fun v => (G.degree v + f v : ℝ) ≤ (1 + γ / 2) * d)
  let U_H : Finset V := W \ U_L
  have hUL_sub : U_L ⊆ W := Finset.filter_subset _ _
  have hUH_sub : U_H ⊆ W := Finset.sdiff_subset
  -- Random bit index type `Idx = U_L ⊕ E(G) ⊕ (Σ v ∈ W, Fin (f v))`!
  let Idx := {v : V // v ∈ U_L} ⊕ {e : Sym2 V // e ∈ G.edgeFinset} ⊕ (Σ v : {v : V // v ∈ W}, Fin (f v.1))
  let qH : ℝ := 2 * ε - ε ^ 2
  have hqH_eq : 1 - qH = (1 - ε) ^ 2 := by dsimp [qH]; ring
  have hqH_bounds : 0 ≤ qH ∧ qH ≤ 1 := ⟨by dsimp [qH]; nlinarith, by dsimp [qH]; nlinarith⟩
  let p : Idx → ℝ := fun idx =>
    match idx with
    | Sum.inl _ => ε
    | Sum.inr (Sum.inl e) =>
        if ∀ x ∈ e.1, x ∈ U_H then qH
        else if ∃ x ∈ e.1, x ∈ U_H then ε
        else 0
    | Sum.inr (Sum.inr ⟨v, _⟩) => if v.1 ∈ U_L then ε else qH
  have hp_bounds : ∀ idx : Idx, 0 ≤ p idx ∧ p idx ≤ 1 := by
    rintro (v | (e | ⟨v, j⟩))
    · exact ⟨le_of_lt hε0, by linarith⟩
    · dsimp [p]; split_ifs
      · exact hqH_bounds
      · exact ⟨le_of_lt hε0, by linarith⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · dsimp [p]; split_ifs
      · exact ⟨le_of_lt hε0, by linarith⟩
      · exact hqH_bounds
  -- Outcome definitions for `S : Finset Idx`:
  let W' (S : Finset Idx) : Finset V :=
    W.filter (fun v => ∀ h : v ∈ U_L, Sum.inl ⟨v, h⟩ ∉ S)
  let G' (S : Finset Idx) : SimpleGraph V :=
    { Adj := fun u v => ∃ h : G.Adj u v, u ∈ W' S ∧ v ∈ W' S ∧
        Sum.inr (Sum.inl ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr h⟩) ∉ S
      symm := ⟨fun u v ⟨h, hu, hv, hne⟩ => ⟨G.symm.symm _ _ h, hv, hu, by
        have heq : (⟨s(v, u), SimpleGraph.mem_edgeFinset.mpr (G.symm.symm _ _ h)⟩ : {e : Sym2 V // e ∈ G.edgeFinset}) =
            ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr h⟩ := Subtype.ext Sym2.eq_swap
        rwa [heq]⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }
  let f' (S : Finset Idx) (v : V) : ℕ :=
    if hv : v ∈ W then
      (Finset.univ.filter (fun j : Fin (f v) => Sum.inr (Sum.inr ⟨⟨v, hv⟩, j⟩) ∉ S)).card
    else 0
  have hf'_le : ∀ S v, f' S v ≤ f v := by
    intro S v; dsimp [f']; split_ifs
    · exact (Finset.card_filter_le _ _).trans (by simp)
    · exact Nat.zero_le _
  let K_ceil : ℕ := Nat.ceil ((1 - 5 / 4 * ε) * d)
  let g_def (S : Finset Idx) (v : V) : ℕ := K_ceil - (G' S).degree v - f' S v
  -- Three bad random variables:
  -- X₁(S) = |W \ W'(S)| (deleted vertices)
  let X1 (S : Finset Idx) : ℝ := ((W \ W' S).card : ℝ)
  -- X₂(S) = |{v ∈ W'(S) | (G' S).degree v > (1 - 7/4 ε) Δ}|
  let X2 (S : Finset Idx) : ℝ := ((W' S |>.filter (fun v => (1 - 7 / 4 * ε) * Δ < ((G' S).degree v : ℝ))).card : ℝ)
  -- X₃(S) = ∑ v ∈ W'(S), g_def S v
  let X3 (S : Finset Idx) : ℝ := ((∑ v ∈ W' S, g_def S v : ℕ) : ℝ)
  -- Bound 1: `E[X1] ≤ ε * W.card`!
  have hE1 : ∑ S : Finset Idx, bernWt p S * X1 S ≤ ε * (W.card : ℝ) := by
    let T_L : Finset Idx := Finset.univ.image (fun v : {v : V // v ∈ U_L} => Sum.inl v)
    have hX1_eq : ∀ S : Finset Idx, X1 S = ((S ∩ T_L).card : ℝ) := by
      intro S; dsimp [X1]; congr 1
      refine Finset.card_bij (fun v hv => Sum.inl ⟨v, by
        rcases Finset.mem_sdiff.mp hv with ⟨hvW, hvnot⟩
        dsimp [W'] at hvnot; rw [Finset.mem_filter] at hvnot
        push Not at hvnot; exact (hvnot hvW).choose⟩) ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_sdiff.mp hv with ⟨hvW, hvnot⟩
        dsimp [W'] at hvnot; rw [Finset.mem_filter] at hvnot; push Not at hvnot
        have hch := (hvnot hvW).choose_spec
        exact Finset.mem_inter.mpr ⟨hch, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · intro v₁ _ v₂ _ heq; exact congrArg Subtype.val (Sum.inl.inj heq)
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxS, hxT⟩
        rcases Finset.mem_image.mp hxT with ⟨⟨v, hvUL⟩, _, rfl⟩
        refine ⟨v, Finset.mem_sdiff.mpr ⟨hUL_sub hvUL, ?_⟩, rfl⟩
        intro hmem; exact (Finset.mem_filter.mp hmem).2 hvUL hxS
    simp_rw [hX1_eq]
    rw [sum_bernWt_card_inter p T_L]
    have hsum_TL : ∑ a ∈ T_L, p a = ε * (U_L.card : ℝ) := by
      dsimp only [T_L]
      rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
      dsimp only [p]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
    rw [hsum_TL]
    have hUL_le : (U_L.card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast Finset.card_le_card hUL_sub
    nlinarith
  -- Helper: for any `v ∈ W`, build its `G.degree v + f v` pairwise disjoint deletion blocks `B_v`!
  -- Specifically, `Tv v := {u : V // G.Adj v u} ⊕ Fin (f v)`, with `card = G.degree v + f v`,
  -- and block `Bv v i : Finset Idx` such that (when `v ∈ W' S`), `i` is deleted iff `(S ∩ Bv v i).Nonempty`!
  let Tv (v : V) : Finset (V ⊕ Fin (f v)) :=
    (G.neighborFinset v).image Sum.inl ∪ (Finset.univ : Finset (Fin (f v))).image Sum.inr
  have hTv_card : ∀ v : V, (Tv v).card = G.degree v + f v := by
    intro v
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h),
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective,
      SimpleGraph.card_neighborFinset_eq_degree, Finset.card_univ, Fintype.card_fin]
  let Bv (v : V) (hv : v ∈ W) (i : V ⊕ Fin (f v)) : Finset Idx :=
    match i with
    | Sum.inl u =>
      if hadj : G.Adj v u then
        let edgeBit : Finset Idx :=
          if v ∈ U_L ∧ u ∈ U_L then ∅ else {Sum.inr (Sum.inl ⟨s(v, u), SimpleGraph.mem_edgeFinset.mpr hadj⟩)}
        let vertBit : Finset Idx :=
          if hu : u ∈ U_L then {Sum.inl ⟨u, hu⟩} else ∅
        edgeBit ∪ vertBit
      else ∅
    | Sum.inr j => {Sum.inr (Sum.inr ⟨⟨v, hv⟩, j⟩)}
  have hBv_disj : ∀ v (hv : v ∈ W), ∀ i₁ ∈ Tv v, ∀ i₂ ∈ Tv v, i₁ ≠ i₂ → Disjoint (Bv v hv i₁) (Bv v hv i₂) := by
    intro v hv i₁ h1 i₂ h2 hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    cases i₁ with
    | inl u₁ =>
      cases i₂ with
      | inl u₂ =>
        have hu12 : u₁ ≠ u₂ := fun h => hne (congrArg Sum.inl h)
        dsimp only [Bv] at hx1 hx2
        by_cases ha1 : G.Adj v u₁
        · simp only [ha1, ↓reduceDIte] at hx1
          by_cases ha2 : G.Adj v u₂
          · simp only [ha2, ↓reduceDIte] at hx2
            rcases Finset.mem_union.mp hx1 with h1e | h1v <;> rcases Finset.mem_union.mp hx2 with h2e | h2v
            · split_ifs at h1e
              · exact Finset.notMem_empty _ h1e
              · split_ifs at h2e
                · exact Finset.notMem_empty _ h2e
                · rw [Finset.mem_singleton] at h1e h2e
                  have hs : s(v, u₁) = s(v, u₂) := congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj (h1e.symm.trans h2e)))
                  rw [Sym2.eq_iff] at hs
                  rcases hs with ⟨_, h⟩ | ⟨h, _⟩
                  · exact hu12 h
                  · exact G.ne_of_adj ha2 h
            · split_ifs at h1e
              · exact Finset.notMem_empty _ h1e
              · split_ifs at h2v
                · rw [Finset.mem_singleton] at h1e h2v; rw [h1e] at h2v; cases h2v
                · exact Finset.notMem_empty _ h2v
            · split_ifs at h1v
              · split_ifs at h2e
                · exact Finset.notMem_empty _ h2e
                · rw [Finset.mem_singleton] at h1v h2e; rw [h1v] at h2e; cases h2e
              · exact Finset.notMem_empty _ h1v
            · split_ifs at h1v
              · split_ifs at h2v
                · rw [Finset.mem_singleton] at h1v h2v
                  exact hu12 (congrArg Subtype.val (Sum.inl.inj (h1v.symm.trans h2v)))
                · exact Finset.notMem_empty _ h2v
              · exact Finset.notMem_empty _ h1v
          · simp only [ha2, ↓reduceDIte] at hx2; exact Finset.notMem_empty _ hx2
        · simp only [ha1, ↓reduceDIte] at hx1; exact Finset.notMem_empty _ hx1
      | inr j₂ =>
        dsimp only [Bv] at hx1 hx2; rw [Finset.mem_singleton] at hx2; subst hx2
        by_cases ha1 : G.Adj v u₁
        · simp only [ha1, ↓reduceDIte] at hx1
          rcases Finset.mem_union.mp hx1 with h1e | h1v
          · split_ifs at h1e
            · exact Finset.notMem_empty _ h1e
            · rw [Finset.mem_singleton] at h1e; cases h1e
          · split_ifs at h1v
            · rw [Finset.mem_singleton] at h1v; cases h1v
            · exact Finset.notMem_empty _ h1v
        · simp only [ha1, ↓reduceDIte] at hx1; exact Finset.notMem_empty _ hx1
    | inr j₁ =>
      cases i₂ with
      | inl u₂ =>
        dsimp only [Bv] at hx1 hx2; rw [Finset.mem_singleton] at hx1; subst hx1
        by_cases ha2 : G.Adj v u₂
        · simp only [ha2, ↓reduceDIte] at hx2
          rcases Finset.mem_union.mp hx2 with h2e | h2v
          · split_ifs at h2e
            · exact Finset.notMem_empty _ h2e
            · rw [Finset.mem_singleton] at h2e; cases h2e
          · split_ifs at h2v
            · rw [Finset.mem_singleton] at h2v; cases h2v
            · exact Finset.notMem_empty _ h2v
        · simp only [ha2, ↓reduceDIte] at hx2; exact Finset.notMem_empty _ hx2
      | inr j₂ =>
        dsimp [Bv] at hx1 hx2; rw [Finset.mem_singleton] at hx1 hx2
        have hsig := Sum.inr.inj (Sum.inr.inj (hx1.symm.trans hx2))
        have hj : j₁ = j₂ := eq_of_heq (Sigma.ext_iff.mp hsig).2
        exact hne (congrArg Sum.inr hj)
  -- Block deletion probability: `ε` if `v ∈ U_L`, and `qH = 2ε - ε²` if `v ∈ U_H`!
  have hBv_prob : ∀ v (hv : v ∈ W), ∀ i ∈ Tv v,
      1 - ∏ a ∈ Bv v hv i, (1 - p a) = if v ∈ U_L then ε else qH := by
    intro v hv i hi
    rcases Finset.mem_union.mp hi with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨u, huN, rfl⟩
      have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).mp huN
      have huW : u ∈ W := (hG_supp v u hadj).2
      dsimp only [Bv]
      simp only [hadj, ↓reduceDIte]
      by_cases hvL : v ∈ U_L <;> by_cases huL : u ∈ U_L
      · simp only [hvL, huL, and_self, ↓reduceIte, ↓reduceDIte, Finset.empty_union, Finset.prod_singleton, p]; ring
      · simp only [hvL, huL, and_false, ↓reduceIte, ↓reduceDIte, Finset.union_empty, Finset.prod_singleton, p]
        have huH : u ∈ U_H := Finset.mem_sdiff.mpr ⟨huW, huL⟩
        have hvH : v ∉ U_H := fun h => (Finset.mem_sdiff.mp h).2 hvL
        have h1' : ¬ (∀ x ∈ s(v, u), x ∈ U_H) := fun h => hvH (h v (by simp))
        have h2' : ∃ x ∈ s(v, u), x ∈ U_H := ⟨u, by simp, huH⟩
        simp only [h1', h2', ↓reduceIte]; ring
      · simp only [hvL, huL, false_and, ↓reduceIte, ↓reduceDIte]
        have hvH : v ∈ U_H := Finset.mem_sdiff.mpr ⟨hv, hvL⟩
        have huH : u ∉ U_H := fun h => (Finset.mem_sdiff.mp h).2 huL
        have hdisj : Disjoint ({Sum.inr (Sum.inl ⟨s(v, u), SimpleGraph.mem_edgeFinset.mpr hadj⟩)} : Finset Idx)
            {Sum.inl ⟨u, huL⟩} := Finset.disjoint_singleton.mpr (by intro h; cases h)
        rw [Finset.prod_union hdisj, Finset.prod_singleton, Finset.prod_singleton]
        dsimp only [p]
        have h1' : ¬ (∀ x ∈ s(v, u), x ∈ U_H) := fun h => huH (h u (by simp))
        have h2' : ∃ x ∈ s(v, u), x ∈ U_H := ⟨v, by simp, hvH⟩
        simp only [h1', h2', ↓reduceIte]; dsimp only [qH]; ring
      · simp only [hvL, huL, false_and, ↓reduceIte, ↓reduceDIte, Finset.union_empty, Finset.prod_singleton, p]
        have hvH : v ∈ U_H := Finset.mem_sdiff.mpr ⟨hv, hvL⟩
        have huH : u ∈ U_H := Finset.mem_sdiff.mpr ⟨huW, huL⟩
        have hall : ∀ x ∈ s(v, u), x ∈ U_H := fun x hx => by rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl; exact hvH; exact huH
        split_ifs; ring
    · rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
      dsimp [Bv]; rw [Finset.prod_singleton]; dsimp [p]; split_ifs <;> ring
  -- Exact count identity: for `v ∈ W' S`, `G.degree v + f v = G' S.degree v + f' S v + |{i ∈ Tv v | (S ∩ Bv v i).Nonempty}|`!
  -- Wait: if `v ∈ U_L` AND `u ∈ U_L`, we didn't put `edgeBit` into `Bv` because `p edgeBit = 0`,
  -- so for any `S` with `bernWt p S > 0`, `Sum.inr (Sum.inl ⟨e, _⟩) ∉ S` for `U_L-U_L` edges!
  have hwt_pos_no_zero : ∀ S : Finset Idx, 0 < bernWt p S → ∀ a ∈ S, p a ≠ 0 := by
    intro S hpos a ha hp0
    have h0 : ∏ b ∈ S, p b = 0 := Finset.prod_eq_zero ha hp0
    unfold bernWt at hpos; rw [h0, zero_mul] at hpos; linarith
  have hdel_eq : ∀ S : Finset Idx, 0 < bernWt p S → ∀ v (hv : v ∈ W), v ∈ W' S →
      (G' S).degree v + f' S v + ((Tv v).filter (fun i => (S ∩ Bv v hv i).Nonempty)).card = G.degree v + f v := by
    intro S hSpos v hv hvW'
    rw [← hTv_card v]
    have hcomp := Finset.card_filter_add_card_filter_not (s := Tv v) (p := fun i => (S ∩ Bv v hv i).Nonempty)
    suffices hkept : ((Tv v).filter (fun i => ¬ (S ∩ Bv v hv i).Nonempty)).card = (G' S).degree v + f' S v by omega
    -- Split `Tv v` into `Sum.inl` (neighbors in `G' S`) and `Sum.inr` (kept aux tokens in `f' S v`)!
    have hdisj : Disjoint (((G.neighborFinset v).image Sum.inl).filter (fun i => ¬ (S ∩ Bv v hv i).Nonempty))
        (((Finset.univ : Finset (Fin (f v))).image Sum.inr).filter (fun i => ¬ (S ∩ Bv v hv i).Nonempty)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨_, _, h⟩; cases h
    rw [show (Tv v).filter (fun i => ¬ (S ∩ Bv v hv i).Nonempty) =
        (((G.neighborFinset v).image Sum.inl).filter (fun i => ¬ (S ∩ Bv v hv i).Nonempty)) ∪
        (((Finset.univ : Finset (Fin (f v))).image Sum.inr).filter (fun i => ¬ (S ∩ Bv v hv i).Nonempty)) by
      dsimp [Tv]; rw [Finset.filter_union], Finset.card_union_of_disjoint hdisj]
    congr 1
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun i _ => match i with | Sum.inl u => u | Sum.inr _ => v) ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨himg, hnot⟩
        rcases Finset.mem_image.mp himg with ⟨u, huN, rfl⟩
        have hadj : G.Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).mp huN
        have huW : u ∈ W := (hG_supp v u hadj).2
        rw [SimpleGraph.mem_neighborFinset]
        refine ⟨hadj, hvW', ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨huW, fun huL huS => hnot ?_⟩
          refine ⟨Sum.inl ⟨u, huL⟩, Finset.mem_inter.mpr ⟨huS, ?_⟩⟩
          dsimp only [Bv]; simp only [hadj, ↓reduceDIte]; exact Finset.mem_union_right _ (by simp only [huL, ↓reduceDIte, Finset.mem_singleton])
        · intro heS
          by_cases hLL : v ∈ U_L ∧ u ∈ U_L
          · apply hwt_pos_no_zero S hSpos _ heS
            dsimp [p]
            have hnoH : ∀ x ∈ s(v, u), x ∉ U_H := fun x hx hxH => by
              rw [Sym2.mem_iff] at hx
              rcases hx with rfl | rfl
              · exact (Finset.mem_sdiff.mp hxH).2 hLL.1
              · exact (Finset.mem_sdiff.mp hxH).2 hLL.2
            have h1' : ¬ (∀ x ∈ s(v, u), x ∈ U_H) := fun h => hnoH v (by simp) (h v (by simp))
            have h2' : ¬ (∃ x ∈ s(v, u), x ∈ U_H) := fun ⟨x, hx, hxH⟩ => hnoH x hx hxH
            simp only [h1', h2', ↓reduceIte]
          · apply hnot
            refine ⟨Sum.inr (Sum.inl ⟨s(v, u), SimpleGraph.mem_edgeFinset.mpr hadj⟩), Finset.mem_inter.mpr ⟨heS, ?_⟩⟩
            dsimp only [Bv]; simp only [hadj, ↓reduceDIte]; exact Finset.mem_union_left _ (by simp only [hLL, ↓reduceIte, Finset.mem_singleton])
      · intro i₁ h1 i₂ h2 heq
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨u₂, _, rfl⟩
        exact congrArg Sum.inl heq
      · intro u hu
        rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hu with ⟨hadj, _, huW', henot⟩
        refine ⟨Sum.inl u, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj), ?_⟩, rfl⟩
        rintro ⟨x, hx⟩
        rcases Finset.mem_inter.mp hx with ⟨hxS, hxB⟩
        dsimp only [Bv] at hxB; simp only [hadj, ↓reduceDIte] at hxB
        rcases Finset.mem_union.mp hxB with hbe | hbv
        · split_ifs at hbe; exact Finset.notMem_empty _ hbe
          rw [Finset.mem_singleton] at hbe; exact henot (hbe ▸ hxS)
        · split_ifs at hbv with huL
          · rw [Finset.mem_singleton] at hbv; exact (Finset.mem_filter.mp huW').2 huL (hbv ▸ hxS)
          · exact Finset.notMem_empty _ hbv
    · dsimp only [f']; simp only [hv, ↓reduceDIte]
      refine Finset.card_bij (fun i hi => match i with | Sum.inr j => j | Sum.inl _ => ⟨0, by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hi).1 with ⟨_, _, h⟩; cases h⟩) ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨himg, hnot⟩
        rcases Finset.mem_image.mp himg with ⟨j, _, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hjS => hnot ?_⟩
        exact ⟨_, Finset.mem_inter.mpr ⟨hjS, by simp [Bv]⟩⟩
      · intro i₁ h1 i₂ h2 heq
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨j₂, _, rfl⟩
        exact congrArg Sum.inr heq
      · intro j hj
        refine ⟨Sum.inr j, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩, rfl⟩
        rintro ⟨x, hx⟩
        rcases Finset.mem_inter.mp hx with ⟨hxS, hxB⟩
        simp only [Bv, Finset.mem_singleton] at hxB
        exact (Finset.mem_filter.mp hj).2 (hxB ▸ hxS)
  -- Bound 2: `E[X2] ≤ W.card * exp (-ε * Δ / 500)`!
  have hE2 : ∑ S : Finset Idx, bernWt p S * X2 S ≤ (W.card : ℝ) * Real.exp (-(ε * Δ / 500)) := by
    have hrew : ∀ S : Finset Idx, X2 S = ∑ v ∈ W, if v ∈ W' S ∧ (1 - 7 / 4 * ε) * Δ < ((G' S).degree v : ℝ) then (1 : ℝ) else 0 := by
      intro S; dsimp [X2]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext v; simp only [Finset.mem_filter, W']; tauto
    simp_rw [hrew, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v ∈ W, ∑ S : Finset Idx, bernWt p S * (if v ∈ W' S ∧ (1 - 7 / 4 * ε) * Δ < ((G' S).degree v : ℝ) then (1 : ℝ) else 0)
        ≤ ∑ _v ∈ W, Real.exp (-(ε * Δ / 500)) := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          by_cases hvL : v ∈ U_L
          · -- For `v ∈ U_L`, `G'.degree v ≤ G.degree v + f v ≤ (1 + γ/2) d < (1 - 7/4 ε) Δ`, so indicator is ALWAYS 0!
            have h0 : ∀ S : Finset Idx, ¬ ((1 - 7 / 4 * ε) * Δ < ((G' S).degree v : ℝ)) := by
              intro S hgt
              have hle1 : (G' S).degree v ≤ G.degree v := SimpleGraph.degree_le_of_le (fun _ _ h => h.1)
              have hle2 : ((G' S).degree v : ℝ) ≤ (G.degree v + f v : ℝ) := by exact_mod_cast (hle1.trans (Nat.le_add_right _ _))
              have hle3 : (G.degree v + f v : ℝ) ≤ (1 + γ / 2) * d := (Finset.mem_filter.mp hvL).2
              rw [hΔ_eq] at hgt
              nlinarith
            have hsum0 : ∑ S : Finset Idx, bernWt p S * (if v ∈ W' S ∧ (1 - 7 / 4 * ε) * Δ < ((G' S).degree v : ℝ) then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero (fun S _ => by have hn : ¬ (v ∈ W' S ∧ (1 - 7 / 4 * ε) * Δ < ((G' S).degree v : ℝ)) := fun h => h0 S h.2; simp only [hn, ↓reduceIte, mul_zero])
            rw [hsum0]; exact Real.exp_nonneg _
          · -- `v ∈ U_H`: `m = G.degree v + f v ≤ Δ`!
            set m : ℕ := G.degree v + f v
            by_cases hm_small : (m : ℝ) ≤ (1 - 7 / 4 * ε) * Δ
            · have hsum0 : ∑ S : Finset Idx, bernWt p S * (if v ∈ W' S ∧ (1 - 7 / 4 * ε) * Δ < ((G' S).degree v : ℝ) then (1 : ℝ) else 0) = 0 := by
                refine Finset.sum_eq_zero (fun S _ => ?_)
                have hn : ¬ (v ∈ W' S ∧ (1 - 7 / 4 * ε) * Δ < ((G' S).degree v : ℝ)) := by
                  rintro ⟨_, hgt⟩
                  have hle : ((G' S).degree v : ℝ) ≤ (m : ℝ) := by
                    exact_mod_cast ((SimpleGraph.degree_le_of_le (G := G' S) (H := G) (fun _ _ h => h.1)).trans (Nat.le_add_right _ _))
                  linarith
                simp only [hn, ↓reduceIte, mul_zero]
              rw [hsum0]; exact Real.exp_nonneg _
            · push Not at hm_small
              have hm_le : (m : ℝ) ≤ Δ := by exact_mod_cast (hdeg v hv).2
              -- Apply `bern_block_chernoff_lower` with `δ = 1 / 15`, `q_lo = qH`!
              have hch := bern_block_chernoff_lower hp_bounds (Tv v) (Bv v hv) (hBv_disj v hv)
                hqH_bounds.1 (fun i hi => by rw [hBv_prob v hv i hi]; simp only [hvL, ↓reduceIte]; exact le_rfl) (by norm_num : (0 : ℝ) < 1 / 15) (by norm_num)
              have hsub : ∑ S : Finset Idx, bernWt p S * (if v ∈ W' S ∧ (1 - 7 / 4 * ε) * Δ < ((G' S).degree v : ℝ) then (1 : ℝ) else 0) ≤
                  ∑ S ∈ (Finset.univ : Finset (Finset Idx)).filter
                    (fun S => (((Tv v).filter (fun i => (S ∩ Bv v hv i).Nonempty)).card : ℝ) ≤ (1 - 1 / 15) * (qH * ((Tv v).card : ℝ))),
                    bernWt p S := by
                calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset Idx)).filter (fun S => 0 < bernWt p S ∧ v ∈ W' S ∧ (1 - 7 / 4 * ε) * Δ < ((G' S).degree v : ℝ)), bernWt p S := by
                        rw [Finset.sum_filter]
                        refine Finset.sum_le_sum (fun S _ => ?_)
                        by_cases hpos : 0 < bernWt p S
                        · by_cases hc : v ∈ W' S ∧ (1 - 7 / 4 * ε) * Δ < ((G' S).degree v : ℝ) <;>
                            simp [hpos, hc]
                        · have h0 : bernWt p S = 0 := le_antisymm (not_lt.mp hpos) (bernWt_nonneg hp_bounds S)
                          rw [h0]; simp
                    _ ≤ _ := by
                        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun S _ _ => bernWt_nonneg hp_bounds S)
                        intro S hS
                        rcases Finset.mem_filter.mp hS with ⟨_, hpos, hvW', hgt⟩
                        refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_⟩
                        have hde := hdel_eq S hpos v hv hvW'
                        have hde_r : ((G' S).degree v : ℝ) + (f' S v : ℝ) + (((Tv v).filter (fun i => (S ∩ Bv v hv i).Nonempty)).card : ℝ) = (m : ℝ) := by
                          exact_mod_cast hde
                        rw [hTv_card v]
                        have hcast_m : ((G.degree v + f v : ℕ) : ℝ) = (m : ℝ) := rfl
                        rw [hcast_m]
                        have hdel_lt : (((Tv v).filter (fun i => (S ∩ Bv v hv i).Nonempty)).card : ℝ) ≤ (7 / 4) * ε * Δ := by
                          have : (0 : ℝ) ≤ (f' S v : ℝ) := Nat.cast_nonneg _
                          linarith
                        have hqm_ge : (7 / 4) * ε * Δ ≤ (1 - 1 / 15) * (qH * (m : ℝ)) := by
                          dsimp [qH]
                          have h1 : (199 / 100 : ℝ) * ε ≤ 2 * ε - ε ^ 2 := by nlinarith
                          have h2 : (393 / 400 : ℝ) * Δ ≤ (m : ℝ) := by nlinarith
                          have h3 : (199 / 100 * ε) * (393 / 400 * Δ) ≤ (2 * ε - ε ^ 2) * (m : ℝ) :=
                            mul_le_mul h1 h2 (by positivity) (by nlinarith)
                          nlinarith
                        linarith
              have hexp_le : -((1 / 15 : ℝ) ^ 2 * (qH * ((Tv v).card : ℝ)) / 4) ≤ -(ε * Δ / 500) := by
                rw [hTv_card v]
                have hcast_m : ((G.degree v + f v : ℕ) : ℝ) = (m : ℝ) := rfl
                rw [hcast_m]
                dsimp [qH]
                have h1 : (199 / 100 : ℝ) * ε ≤ 2 * ε - ε ^ 2 := by nlinarith
                have h2 : (393 / 400 : ℝ) * Δ ≤ (m : ℝ) := by nlinarith
                have h3 : (199 / 100 * ε) * (393 / 400 * Δ) ≤ (2 * ε - ε ^ 2) * (m : ℝ) :=
                  mul_le_mul h1 h2 (by positivity) (by nlinarith)
                nlinarith
              exact hsub.trans (hch.trans (Real.exp_le_exp.mpr hexp_le))
      _ = (W.card : ℝ) * Real.exp (-(ε * Δ / 500)) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Bound 3: `E[X3] ≤ 10 * W.card * exp (-ε * d / 64)`!
  have hE3 : ∑ S : Finset Idx, bernWt p S * X3 S ≤ 10 * (W.card : ℝ) * Real.exp (-(ε * d / 64)) := by
    have hg_sum : ∀ S : Finset Idx, X3 S =
        ∑ v ∈ W, ∑ t ∈ Finset.Icc 1 K_ceil, if v ∈ W' S ∧ t ≤ g_def S v then (1 : ℝ) else 0 := by
      intro S; dsimp [X3]
      push_cast
      have h1 : ∑ v ∈ W' S, (g_def S v : ℝ) = ∑ v ∈ W, if v ∈ W' S then (g_def S v : ℝ) else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext v; simp [W']
      rw [h1]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases hvW' : v ∈ W' S
      · simp only [hvW', ↓reduceIte, true_and]
        have hleK : g_def S v ≤ K_ceil := Nat.sub_le _ _ |>.trans (Nat.sub_le _ _)
        have hfilt : (Finset.Icc 1 K_ceil).filter (fun t => t ≤ g_def S v) = Finset.Icc 1 (g_def S v) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        have : g_def S v + 1 - 1 = g_def S v := by omega
        rw [this]
      · simp only [hvW', ↓reduceIte, false_and, Finset.sum_const_zero]
    simp_rw [hg_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ v ∈ W, ∑ S : Finset Idx, ∑ t ∈ Finset.Icc 1 K_ceil,
            bernWt p S * (if v ∈ W' S ∧ t ≤ g_def S v then (1 : ℝ) else 0)
        ≤ ∑ _v ∈ W, 10 * Real.exp (-(ε * d / 64)) := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          rw [Finset.sum_comm]
          have hterm : ∀ t ∈ Finset.Icc 1 K_ceil,
              ∑ S : Finset Idx, bernWt p S * (if v ∈ W' S ∧ t ≤ g_def S v then (1 : ℝ) else 0) ≤
                Real.exp (-(ε * d / 64)) * (Real.exp (-(1 / 8 : ℝ))) ^ (t - 1) := by
            intro t ht
            have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
            set m : ℕ := G.degree v + f v
            have hm_ge : d ≤ (m : ℝ) := by exact_mod_cast (hdeg v hv).1
            have hK_le : (K_ceil : ℝ) ≤ (1 - 5 / 4 * ε) * d + 1 := by
              have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (1 - 5 / 4 * ε) * d by nlinarith)
              linarith
            by_cases hvL : v ∈ U_L
            · -- `v ∈ U_L`: `q = ε`, `δ = 1 / 4`, `s = (t - 1 : ℝ)`!
              have hch := bern_block_chernoff_upper_tail hp_bounds (Tv v) (Bv v hv) (hBv_disj v hv)
                (q_hi := ε) (δ := 1 / 4) (s := ((t - 1 : ℕ) : ℝ))
                (fun i hi => by rw [hBv_prob v hv i hi]; simp only [hvL, ↓reduceIte]; exact le_rfl) (by norm_num) (by norm_num) (Nat.cast_nonneg _)
              have hsub : ∑ S : Finset Idx, bernWt p S * (if v ∈ W' S ∧ t ≤ g_def S v then (1 : ℝ) else 0) ≤
                  ∑ S ∈ (Finset.univ : Finset (Finset Idx)).filter
                    (fun S => (1 + 1 / 4) * (ε * ((Tv v).card : ℝ)) + ((t - 1 : ℕ) : ℝ) ≤
                      (((Tv v).filter (fun i => (S ∩ Bv v hv i).Nonempty)).card : ℝ)), bernWt p S := by
                calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset Idx)).filter (fun S => 0 < bernWt p S ∧ v ∈ W' S ∧ t ≤ g_def S v), bernWt p S := by
                      rw [Finset.sum_filter]
                      refine Finset.sum_le_sum (fun S _ => ?_)
                      by_cases hpos : 0 < bernWt p S
                      · by_cases hc : v ∈ W' S ∧ t ≤ g_def S v <;> simp [hpos, hc]
                      · have h0 : bernWt p S = 0 := le_antisymm (not_lt.mp hpos) (bernWt_nonneg hp_bounds S)
                        rw [h0]; simp
                  _ ≤ _ := by
                      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun S _ _ => bernWt_nonneg hp_bounds S)
                      intro S hS
                      rcases Finset.mem_filter.mp hS with ⟨_, hpos, hvW', htg⟩
                      refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_⟩
                      have hde := hdel_eq S hpos v hv hvW'
                      have hde_r : ((G' S).degree v : ℝ) + (f' S v : ℝ) + (((Tv v).filter (fun i => (S ∩ Bv v hv i).Nonempty)).card : ℝ) = (m : ℝ) := by
                        exact_mod_cast hde
                      have hgf_le : ((G' S).degree v : ℝ) + (f' S v : ℝ) + (t : ℝ) ≤ (K_ceil : ℝ) := by
                        have : (G' S).degree v + f' S v + t ≤ K_ceil := by dsimp [g_def] at htg; omega
                        exact_mod_cast this
                      rw [hTv_card v]
                      have hcast_m : ((G.degree v + f v : ℕ) : ℝ) = (m : ℝ) := rfl
                      have ht_r : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht1, Nat.cast_one]
                      rw [hcast_m, ht_r]; nlinarith
              have hexp_le : Real.exp (-((1 / 4 : ℝ) ^ 2 * (ε * ((Tv v).card : ℝ)) / 4) - (1 / 4) * ((t - 1 : ℕ) : ℝ) / 2) ≤
                  Real.exp (-(ε * d / 64)) * (Real.exp (-(1 / 8 : ℝ))) ^ (t - 1) := by
                rw [← Real.exp_nat_mul, ← Real.exp_add, hTv_card v]
                have hcast_m : ((G.degree v + f v : ℕ) : ℝ) = (m : ℝ) := rfl
                rw [hcast_m]
                exact Real.exp_le_exp.mpr (by nlinarith)
              exact hsub.trans (hch.trans hexp_le)
            · -- `v ∈ U_H`: `m > (1 + γ / 2) d ≥ (1 + 5 ε) d`, `q = qH`, `δ = 1 / 2`, `s = (t - 1 : ℝ)`!
              have hm_gt : (1 + 5 * ε) * d < (m : ℝ) := by
                have hnotL : ¬ ((G.degree v + f v : ℝ) ≤ (1 + γ / 2) * d) := fun h => hvL (Finset.mem_filter.mpr ⟨hv, h⟩)
                push Not at hnotL
                have hm_cast : (m : ℝ) = (G.degree v : ℝ) + (f v : ℝ) := by dsimp only [m]; push_cast; rfl
                nlinarith
              have hch := bern_block_chernoff_upper_tail hp_bounds (Tv v) (Bv v hv) (hBv_disj v hv)
                (q_hi := qH) (δ := 1 / 2) (s := ((t - 1 : ℕ) : ℝ))
                (fun i hi => by rw [hBv_prob v hv i hi]; simp only [hvL, ↓reduceIte]; exact le_rfl) (by norm_num) (by norm_num) (Nat.cast_nonneg _)
              have hsub : ∑ S : Finset Idx, bernWt p S * (if v ∈ W' S ∧ t ≤ g_def S v then (1 : ℝ) else 0) ≤
                  ∑ S ∈ (Finset.univ : Finset (Finset Idx)).filter
                    (fun S => (1 + 1 / 2) * (qH * ((Tv v).card : ℝ)) + ((t - 1 : ℕ) : ℝ) ≤
                      (((Tv v).filter (fun i => (S ∩ Bv v hv i).Nonempty)).card : ℝ)), bernWt p S := by
                calc _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset Idx)).filter (fun S => 0 < bernWt p S ∧ v ∈ W' S ∧ t ≤ g_def S v), bernWt p S := by
                      rw [Finset.sum_filter]
                      refine Finset.sum_le_sum (fun S _ => ?_)
                      by_cases hpos : 0 < bernWt p S
                      · by_cases hc : v ∈ W' S ∧ t ≤ g_def S v <;> simp [hpos, hc]
                      · have h0 : bernWt p S = 0 := le_antisymm (not_lt.mp hpos) (bernWt_nonneg hp_bounds S)
                        rw [h0]; simp
                  _ ≤ _ := by
                      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun S _ _ => bernWt_nonneg hp_bounds S)
                      intro S hS
                      rcases Finset.mem_filter.mp hS with ⟨_, hpos, hvW', htg⟩
                      refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_⟩
                      have hde := hdel_eq S hpos v hv hvW'
                      have hde_r : ((G' S).degree v : ℝ) + (f' S v : ℝ) + (((Tv v).filter (fun i => (S ∩ Bv v hv i).Nonempty)).card : ℝ) = (m : ℝ) := by
                        exact_mod_cast hde
                      have hgf_le : ((G' S).degree v : ℝ) + (f' S v : ℝ) + (t : ℝ) ≤ (K_ceil : ℝ) := by
                        have : (G' S).degree v + f' S v + t ≤ K_ceil := by dsimp [g_def] at htg; omega
                        exact_mod_cast this
                      rw [hTv_card v]
                      have hcast_m : ((G.degree v + f v : ℕ) : ℝ) = (m : ℝ) := rfl
                      have ht_r : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht1, Nat.cast_one]
                      rw [hcast_m, ht_r]
                      -- Check `(1 - 5/4 ε) d ≤ (1 - 3 ε) m` and `(3/2) qH m ≤ 3 ε m`!
                      have h3m : (1 - 5 / 4 * ε) * d ≤ (1 - 3 * ε) * (m : ℝ) := by
                        have h1 : (1 - 5 / 4 * ε) ≤ (1 - 3 * ε) * (1 + 5 * ε) := by nlinarith
                        have h2 : (1 - 3 * ε) * ((1 + 5 * ε) * d) ≤ (1 - 3 * ε) * (m : ℝ) :=
                          mul_le_mul_of_nonneg_left (le_of_lt hm_gt) (by linarith)
                        nlinarith
                      dsimp [qH]; nlinarith
              have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 * (qH * ((Tv v).card : ℝ)) / 4) - (1 / 2) * ((t - 1 : ℕ) : ℝ) / 2) ≤
                  Real.exp (-(ε * d / 64)) * (Real.exp (-(1 / 8 : ℝ))) ^ (t - 1) := by
                rw [← Real.exp_nat_mul, ← Real.exp_add, hTv_card v]
                have hcast_m : ((G.degree v + f v : ℕ) : ℝ) = (m : ℝ) := rfl
                rw [hcast_m]
                have hqm : ε * d ≤ qH * (m : ℝ) := by dsimp [qH]; nlinarith
                have ht_nn : (0 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
                exact Real.exp_le_exp.mpr (by nlinarith)
              exact hsub.trans (hch.trans hexp_le)
          calc ∑ t ∈ Finset.Icc 1 K_ceil, ∑ S : Finset Idx,
                  bernWt p S * (if v ∈ W' S ∧ t ≤ g_def S v then (1 : ℝ) else 0)
              ≤ ∑ t ∈ Finset.Icc 1 K_ceil, Real.exp (-(ε * d / 64)) * (Real.exp (-(1 / 8 : ℝ))) ^ (t - 1) :=
                Finset.sum_le_sum hterm
            _ = Real.exp (-(ε * d / 64)) * ∑ t ∈ Finset.Icc 1 K_ceil, (Real.exp (-(1 / 8 : ℝ))) ^ (t - 1) := by
                rw [← Finset.mul_sum]
            _ ≤ Real.exp (-(ε * d / 64)) * 10 := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
                -- Reindex `t ∈ Icc 1 K_ceil` to `j ∈ range K_ceil` and bound geometric sum by `1 / (1 - e^{-1/8}) ≤ 10`!
                have hsum_eq : ∑ t ∈ Finset.Icc 1 K_ceil, (Real.exp (-(1 / 8 : ℝ))) ^ (t - 1) =
                    ∑ j ∈ Finset.range K_ceil, (Real.exp (-(1 / 8 : ℝ))) ^ j := by
                  refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
                  · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
                  · intro t₁ h1 t₂ h2 heq; rw [Finset.mem_Icc] at h1 h2; omega
                  · intro j hj; rw [Finset.mem_range] at hj
                    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro _ _; rfl
                rw [hsum_eq]
                set r := Real.exp (-(1 / 8 : ℝ))
                have hr_le : r ≤ 9 / 10 := by
                  have := exp_neg_le_one_sub_add_half_sq (show (0 : ℝ) ≤ 1 / 8 by norm_num)
                  linarith
                have hr_nn : 0 ≤ r := Real.exp_nonneg _
                have hgeo : (1 - r) * ∑ j ∈ Finset.range K_ceil, r ^ j = 1 - r ^ K_ceil := by
                  have := geom_sum_mul r K_ceil; linarith
                have hpow_nn : 0 ≤ r ^ K_ceil := pow_nonneg hr_nn _
                have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K_ceil, r ^ j := Finset.sum_nonneg (fun _ _ => pow_nonneg hr_nn _)
                nlinarith
            _ = 10 * Real.exp (-(ε * d / 64)) := by ring
      _ = 10 * (W.card : ℝ) * Real.exp (-(ε * d / 64)) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Apply `bern_markov_four` to `X1`, `X2`, `X3`: union bound `≤ 3 / 4 < 1` gives a GOOD outcome `S`!
  have hWnn_r : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
  have hP1 := bern_markov_four hp_bounds X1 (fun _ => Nat.cast_nonneg _) (mul_nonneg (le_of_lt hε0) hWnn_r) hE1
  have hP2 := bern_markov_four hp_bounds X2 (fun _ => Nat.cast_nonneg _) (mul_nonneg hWnn_r (Real.exp_nonneg _)) hE2
  have hP3 := bern_markov_four hp_bounds X3 (fun _ => Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hWnn_r) (Real.exp_nonneg _)) hE3
  have hex_good : ∃ S : Finset Idx,
      X1 S ≤ 4 * (ε * (W.card : ℝ)) ∧
      X2 S ≤ 4 * ((W.card : ℝ) * Real.exp (-(ε * Δ / 500))) ∧
      X3 S ≤ 4 * (10 * (W.card : ℝ) * Real.exp (-(ε * d / 64))) := by
    by_contra hall
    push Not at hall
    let B1 := (Finset.univ : Finset (Finset Idx)).filter (fun S => 4 * (ε * (W.card : ℝ)) < X1 S)
    let B2 := (Finset.univ : Finset (Finset Idx)).filter (fun S => 4 * ((W.card : ℝ) * Real.exp (-(ε * Δ / 500))) < X2 S)
    let B3 := (Finset.univ : Finset (Finset Idx)).filter (fun S => 4 * (10 * (W.card : ℝ) * Real.exp (-(ε * d / 64))) < X3 S)
    have hcov : (Finset.univ : Finset (Finset Idx)) ⊆ B1 ∪ (B2 ∪ B3) := by
      intro S _
      by_cases h1 : 4 * (ε * (W.card : ℝ)) < X1 S
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h1⟩)
      · by_cases h2 : 4 * ((W.card : ℝ) * Real.exp (-(ε * Δ / 500))) < X2 S
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hall S (not_lt.mp h1) (not_lt.mp h2)⟩))
    have h1_le : (1 : ℝ) ≤ ∑ S ∈ B1 ∪ (B2 ∪ B3), bernWt p S := by
      rw [← sum_bernWt_eq_one p]
      exact Finset.sum_le_sum_of_subset_of_nonneg hcov (fun S _ _ => bernWt_nonneg hp_bounds S)
    have hunion1 : ∑ S ∈ B1 ∪ (B2 ∪ B3), bernWt p S ≤ (∑ S ∈ B1, bernWt p S) + (∑ S ∈ B2 ∪ B3, bernWt p S) := by
      have h := Finset.sum_union_inter (s₁ := B1) (s₂ := B2 ∪ B3) (f := bernWt p)
      have hnn : 0 ≤ ∑ S ∈ B1 ∩ (B2 ∪ B3), bernWt p S := Finset.sum_nonneg (fun S _ => bernWt_nonneg hp_bounds S)
      linarith
    have hunion2 : ∑ S ∈ B2 ∪ B3, bernWt p S ≤ (∑ S ∈ B2, bernWt p S) + (∑ S ∈ B3, bernWt p S) := by
      have h := Finset.sum_union_inter (s₁ := B2) (s₂ := B3) (f := bernWt p)
      have hnn : 0 ≤ ∑ S ∈ B2 ∩ B3, bernWt p S := Finset.sum_nonneg (fun S _ => bernWt_nonneg hp_bounds S)
      linarith
    linarith
  obtain ⟨S, hS1, hS2, hS3⟩ := hex_good
  -- Delete excess edges at vertices with `(G' S).degree v > D_cap := ⌊(1 - 7/4 ε) Δ⌋`!
  let D_cap : ℕ := Nat.floor ((1 - 7 / 4 * ε) * Δ)
  obtain ⟨G'', _, hG''_le, hG''_deg, hG''_diff⟩ := delete_excess_edges (G' S) (W' S) D_cap
  -- Define `f'' v := min (f' S v + g_def S v + ((G' S).degree v - G''.degree v)) (D_cap - G''.degree v)`!
  let f'' : V → ℕ := fun v => min (f' S v + g_def S v + ((G' S).degree v - G''.degree v)) (D_cap - G''.degree v)
  have hK_le_D : K_ceil ≤ D_cap := by
    dsimp [K_ceil, D_cap]
    have hgap : (1 - 5 / 4 * ε) * d + 1 ≤ (1 - 7 / 4 * ε) * Δ := by
      -- Since `Δ ≥ (1 + 10 ε) d`, `(1 - 7/4 ε) Δ - (1 - 5/4 ε) d ≥ (1 - 7/4 ε)(1 + 10 ε) d - (1 - 5/4 ε) d = (19/2 - 35/2 ε) ε d ≥ 9 ε d ≥ 9 * 10^6 ≥ 1`!
      have h1 : (1 - 7 / 4 * ε) * ((1 + 10 * ε) * d) ≤ (1 - 7 / 4 * ε) * Δ :=
        mul_le_mul_of_nonneg_left hΔ_ge (by linarith)
      nlinarith
    have h1 : (K_ceil : ℝ) ≤ (1 - 5 / 4 * ε) * d + 1 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (1 - 5 / 4 * ε) * d by nlinarith); linarith
    have h2 : (K_ceil : ℝ) ≤ (1 - 7 / 4 * ε) * Δ := by linarith
    exact Nat.le_floor h2
  refine ⟨W' S, G'', inferInstance, f'', Finset.filter_subset _ _,
    le_trans hG''_le (fun _ _ h => h.1),
    fun u v h => ⟨(hG''_le h).2.1, (hG''_le h).2.2.1⟩, ?_, ?_, ?_⟩
  · -- `|W' S| ≥ (1 - 4 ε) |W|`
    have hsub : W' S ⊆ W := Finset.filter_subset _ _
    have hcard_eq : (W \ W' S).card + (W' S).card = W.card := Finset.card_sdiff_add_card_eq_card hsub
    have hcard_r : X1 S + ((W' S).card : ℝ) = (W.card : ℝ) := by dsimp [X1]; exact_mod_cast hcard_eq
    linarith
  · -- `∑ f'' ≤ ∑ f + |W| * exp (-ε d / 1000)`
    have hf''_sum_le : ∑ v ∈ W' S, f'' v ≤
        (∑ v ∈ W, f v) + (∑ v ∈ W' S, g_def S v) + (∑ v ∈ W' S, ((G' S).degree v - G''.degree v)) := by
      calc ∑ v ∈ W' S, f'' v
          ≤ ∑ v ∈ W' S, (f' S v + g_def S v + ((G' S).degree v - G''.degree v)) :=
            Finset.sum_le_sum (fun v _ => min_le_left _ _)
        _ = (∑ v ∈ W' S, f' S v) + (∑ v ∈ W' S, g_def S v) + (∑ v ∈ W' S, ((G' S).degree v - G''.degree v)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ (∑ v ∈ W, f v) + (∑ v ∈ W' S, g_def S v) + (∑ v ∈ W' S, ((G' S).degree v - G''.degree v)) := by
            have h1 : ∑ v ∈ W' S, f' S v ≤ ∑ v ∈ W, f v :=
              (Finset.sum_le_sum (fun v _ => hf'_le S v)).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
            omega
    -- Bound `∑ v ∈ W' S, ((G' S).degree v - D_cap) ≤ X2 S * (2 * ε * Δ)`!
    have hexcess_r : ((∑ v ∈ W' S, ((G' S).degree v - D_cap) : ℕ) : ℝ) ≤ X2 S * (2 * ε * Δ) := by
      have hterm : ∀ v ∈ W' S, (((G' S).degree v - D_cap : ℕ) : ℝ) ≤
          if (1 - 7 / 4 * ε) * Δ < ((G' S).degree v : ℝ) then 2 * ε * Δ else 0 := by
        intro v hv
        split_ifs with hgt
        · have hvW : v ∈ W := (Finset.mem_filter.mp hv).1
          have hdeg_le : ((G' S).degree v : ℝ) ≤ Δ := by
            have h1 : (G' S).degree v ≤ G.degree v + f v :=
              (SimpleGraph.degree_le_of_le (G := G' S) (H := G) (fun _ _ h => h.1)).trans (Nat.le_add_right _ _)
            exact le_trans (by exact_mod_cast h1) (hdeg v hvW).2
          have hD_gt : (1 - 7 / 4 * ε) * Δ - 1 < (D_cap : ℝ) := Nat.sub_one_lt_floor _
          have hle_D : D_cap ≤ (G' S).degree v := by
            have : (D_cap : ℝ) ≤ (1 - 7 / 4 * ε) * Δ := Nat.floor_le (by nlinarith)
            exact_mod_cast le_of_lt (lt_of_le_of_lt this hgt)
          rw [Nat.cast_sub hle_D]
          have hεΔ : (10 ^ 6 : ℝ) ≤ ε * Δ := by nlinarith
          linarith
        · push Not at hgt
          have hle : (G' S).degree v ≤ D_cap := Nat.le_floor hgt
          have : (G' S).degree v - D_cap = 0 := by omega
          rw [this]; simp
      calc ((∑ v ∈ W' S, ((G' S).degree v - D_cap) : ℕ) : ℝ)
          = ∑ v ∈ W' S, (((G' S).degree v - D_cap : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ∑ v ∈ W' S, (if (1 - 7 / 4 * ε) * Δ < ((G' S).degree v : ℝ) then 2 * ε * Δ else 0) :=
            Finset.sum_le_sum hterm
        _ = X2 S * (2 * ε * Δ) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hdiff_r : ((∑ v ∈ W' S, ((G' S).degree v - G''.degree v) : ℕ) : ℝ) ≤ 2 * (X2 S * (2 * ε * Δ)) := by
      have h1 : ((∑ v ∈ W' S, ((G' S).degree v - G''.degree v) : ℕ) : ℝ) ≤
          2 * ((∑ v ∈ W' S, ((G' S).degree v - D_cap) : ℕ) : ℝ) := by
        have hnat : (∑ v ∈ W' S, ((G' S).degree v - G''.degree v)) ≤
            2 * (∑ v ∈ W' S, ((G' S).degree v - D_cap)) := by
          convert hG''_diff
        exact_mod_cast hnat
      linarith
    have hf''_r : ((∑ v ∈ W' S, f'' v : ℕ) : ℝ) ≤
        ((∑ v ∈ W, f v : ℕ) : ℝ) + X3 S + 2 * (X2 S * (2 * ε * Δ)) := by
      have h1 : ((∑ v ∈ W' S, f'' v : ℕ) : ℝ) ≤
          ((∑ v ∈ W, f v : ℕ) : ℝ) + X3 S + ((∑ v ∈ W' S, ((G' S).degree v - G''.degree v) : ℕ) : ℝ) := by
        dsimp [X3]; exact_mod_cast hf''_sum_le
      linarith
    -- Numerical check: `40 * exp(-x/64) + 16 * y * exp(-y/500) ≤ exp(-x/1000)` for `x = ε d ≥ 10^6`, `y = ε Δ ≥ x`!
    set x := ε * d
    set y := ε * Δ
    have hy_ge_x : x ≤ y := by dsimp [x, y]; nlinarith
    have hnum1 : 40 * Real.exp (-(x / 64)) ≤ (1 / 2) * Real.exp (-(x / 1000)) := by
      have hmul : (80 : ℝ) ≤ Real.exp (x / 64 - x / 1000) := by
        have h1 := Real.add_one_le_exp (x / 64 - x / 1000)
        linarith
      have hpos : 0 < Real.exp (x / 64) := Real.exp_pos _
      rw [Real.exp_neg, Real.exp_neg]
      have h2 : Real.exp (x / 64 - x / 1000) = Real.exp (x / 64) * (Real.exp (x / 1000))⁻¹ := by
        rw [Real.exp_sub, div_eq_mul_inv]
      rw [h2] at hmul
      have h3 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (le_of_lt hpos))
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul] at h3
      linarith
    have hnum2 : 16 * y * Real.exp (-(y / 500)) ≤ (1 / 2) * Real.exp (-(x / 1000)) := by
      have hquad : 32 * y ≤ Real.exp (y / 1000) := by
        have h1_eq : 1 + y / 1000 + (y / 1000) ^ 2 / 2 + y ^ 3 / (6 * 10 ^ 9) =
            ∑ i ∈ Finset.range 4, (y / 1000) ^ i / (i.factorial : ℝ) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
          norm_num [Nat.factorial]; ring
        have h1 := Real.sum_le_exp_of_nonneg (show 0 ≤ y / 1000 by linarith) 4
        rw [← h1_eq] at h1
        have hy_ge : (10 ^ 6 : ℝ) ≤ y := by linarith
        have hy2 : (10 ^ 12 : ℝ) ≤ y ^ 2 := by nlinarith
        have hcub : (10 ^ 12 : ℝ) * y ≤ y ^ 3 := by
          have : y ^ 3 = y ^ 2 * y := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hy2 (by linarith)
        have hsq_nn : (0 : ℝ) ≤ (y / 1000) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
        linarith
      have hy_pos : 0 < Real.exp (y / 500) := Real.exp_pos _
      have hsplit : Real.exp (y / 500) = Real.exp (y / 1000) * Real.exp (y / 1000) := by
        rw [← Real.exp_add]; congr 1; ring
      have hbound_y : 16 * y * Real.exp (-(y / 500)) ≤ (1 / 2) * Real.exp (-(y / 1000)) := by
        rw [Real.exp_neg, Real.exp_neg, hsplit, mul_inv]
        have hpos1 : 0 < Real.exp (y / 1000) := Real.exp_pos _
        have h1 := mul_le_mul_of_nonneg_left hquad (inv_nonneg.mpr (le_of_lt hpos1))
        rw [inv_mul_cancel₀ (ne_of_gt hpos1)] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (le_of_lt hpos1))
        linarith
      have hmono : Real.exp (-(y / 1000)) ≤ Real.exp (-(x / 1000)) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hW_nn : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
    have hcomb : X3 S + 2 * (X2 S * (2 * y)) ≤ (W.card : ℝ) * Real.exp (-(x / 1000)) := by
      have h1 : 2 * (X2 S * (2 * y)) ≤ 2 * ((4 * ((W.card : ℝ) * Real.exp (-(y / 500)))) * (2 * y)) := by
        have hy_nn : 0 ≤ y := by linarith
        nlinarith
      nlinarith
    linarith
  · -- `(1 - 5/4 ε) d ≤ d_{G''}(v) + f''(v) ≤ (1 - 7/4 ε) Δ` for every `v ∈ W' S`!
    intro v hv
    have hdeg_cap : G''.degree v ≤ D_cap := hG''_deg v hv
    have hdeg_le' : G''.degree v ≤ (G' S).degree v := SimpleGraph.degree_le_of_le hG''_le
    constructor
    · have hge_K : K_ceil ≤ G''.degree v + f'' v := by
        dsimp [f'', g_def]
        rcases le_total (f' S v + (K_ceil - (G' S).degree v - f' S v) + ((G' S).degree v - G''.degree v))
            (D_cap - G''.degree v) with h | h
        · rw [min_eq_left h]; omega
        · rw [min_eq_right h]; omega
      have h1 : (1 - 5 / 4 * ε) * d ≤ (K_ceil : ℝ) := Nat.le_ceil _
      have h2 : (K_ceil : ℝ) ≤ (G''.degree v + f'' v : ℝ) := by exact_mod_cast hge_K
      linarith
    · have hle_D : G''.degree v + f'' v ≤ D_cap := by
        dsimp [f'']
        have := min_le_right (f' S v + g_def S v + ((G' S).degree v - G''.degree v)) (D_cap - G''.degree v)
        omega
      have h1 : (G''.degree v + f'' v : ℝ) ≤ (D_cap : ℝ) := by exact_mod_cast hle_D
      have h2 : (D_cap : ℝ) ≤ (1 - 7 / 4 * ε) * Δ := Nat.floor_le (by nlinarith)
      linarith

set_option maxHeartbeats 600000 in
/-- **CJMM Iterated Near-Regularization (`[CJMM24]` Lemma 2.3 + Theorem 2.1):**
For any `lam ≥ 1` and `d ≥ 10^8 * lam^3`, any graph `G` supported on a nonempty `W : Finset V`
with `d ≤ G.degree v ≤ lam * d` for all `v ∈ W` contains a nonempty subset `W' ⊆ W` and a subgraph
`H ≤ G` supported on `W'` with average degree `d' ≥ d / (2 * lam^3)` and maximum degree `≤ d' + 10^8`. -/
lemma cjmm_constant_diff {V : Type*} [Fintype V] [DecidableEq V]
    (W : Finset V) (hWne : W.Nonempty)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG_supp : ∀ u v, G.Adj u v → u ∈ W ∧ v ∈ W)
    (lam d : ℝ) (hlam : 1 ≤ lam) (hd_large : (10 ^ 8 : ℝ) * lam ^ 3 ≤ d)
    (hdeg : ∀ v ∈ W, d ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ lam * d) :
    ∃ (W' : Finset V) (H : SimpleGraph V) (_ : DecidableRel H.Adj) (d' : ℝ),
      W' ⊆ W ∧ W'.Nonempty ∧ H ≤ G ∧ (∀ u v, H.Adj u v → u ∈ W' ∧ v ∈ W') ∧
      d / (2 * lam ^ 3) ≤ d' ∧
      d' * (W'.card : ℝ) ≤ ((∑ v ∈ W', H.degree v : ℕ) : ℝ) ∧
      ∀ v ∈ W', (H.degree v : ℝ) ≤ d' + 10 ^ 8 := by
  classical
  have hlam_pos : 0 < lam := by linarith
  have hd_pos : 0 < d := by have : 0 < lam ^ 3 := pow_pos hlam_pos 3; nlinarith
  -- Step-fuel induction: maintain `(W_j, G_j, f_j, d_j, Δ_j, P_j, hasPrev, prev)` where
  -- `ε_j := min (1/100) ((Δ_j - d_j) / (10 * d_j))` decays by `≤ 99/100` each step!
  have hiter : ∀ (fuel : ℕ) (Wj : Finset V) (Gj : SimpleGraph V) [DecidableRel Gj.Adj]
      (fj : V → ℕ) (dj Δj Pj prev : ℝ) (hasPrev : Bool),
      Wj ⊆ W → Gj ≤ G → (∀ u v, Gj.Adj u v → u ∈ Wj ∧ v ∈ Wj) →
      0 < Pj → Pj ≤ 1 →
      0 < dj → dj ≤ Δj →
      Δj ≤ lam * Pj * dj →
      d * Pj ^ 3 ≤ dj →
      (W.card : ℝ) * Pj ^ 10 ≤ (Wj.card : ℝ) →
      (∀ v ∈ Wj, dj ≤ (Gj.degree v + fj v : ℝ) ∧ (Gj.degree v + fj v : ℝ) ≤ Δj) →
      (if hasPrev then
        (10 ^ 6 : ℝ) ≤ prev ∧
        ((∑ v ∈ Wj, fj v : ℕ) : ℝ) ≤ (Wj.card : ℝ) * Real.exp (-(prev / 2000)) ∧
        (Δj > dj + 10 ^ 7 → min (1 / 100) ((Δj - dj) / (10 * dj)) * dj ≤ (99 / 100) * prev)
      else ∑ v ∈ Wj, fj v = 0) →
      (Δj > dj + 10 ^ 7 → min (1 / 100) ((Δj - dj) / (10 * dj)) * dj * (99 / 100) ^ fuel < 10 ^ 6) →
      ∃ (W' : Finset V) (H : SimpleGraph V) (_ : DecidableRel H.Adj) (f' : V → ℕ) (d' : ℝ),
        W' ⊆ W ∧ W'.Nonempty ∧ H ≤ G ∧ (∀ u v, H.Adj u v → u ∈ W' ∧ v ∈ W') ∧
        d / lam ^ 3 ≤ d' ∧
        ((∑ v ∈ W', f' v : ℕ) : ℝ) ≤ (W'.card : ℝ) ∧
        ∀ v ∈ W', d' ≤ (H.degree v + f' v : ℝ) ∧ (H.degree v + f' v : ℝ) ≤ d' + 10 ^ 7 := by
    intro fuel
    induction fuel with
    | zero =>
      intro Wj Gj _ fj dj Δj Pj prev hasPrev hsub hle hsupp hPj0 hPj1 hdj0 hdjΔ hrat hd_lb hW_lb hdegj hprev hfuel
      have hPj_ge : 1 / lam ≤ Pj := by
        rw [div_le_iff₀ hlam_pos]; nlinarith
      have hdj_ge : d / lam ^ 3 ≤ dj := by
        have h1 : (1 / lam) ^ 3 ≤ Pj ^ 3 := pow_le_pow_left₀ (by positivity) hPj_ge 3
        have h2 : d * (1 / lam) ^ 3 ≤ d * Pj ^ 3 := mul_le_mul_of_nonneg_left h1 (le_of_lt hd_pos)
        rw [div_pow, one_pow, mul_one_div] at h2; linarith
      have hWj_ne : Wj.Nonempty := by
        rw [← Finset.card_pos]
        have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hWne
        have hpos : (0 : ℝ) < (Wj.card : ℝ) := lt_of_lt_of_le (mul_pos hWpos (pow_pos hPj0 10)) hW_lb
        exact_mod_cast hpos
      have hstop : Δj ≤ dj + 10 ^ 7 := by
        by_contra hgt; push Not at hgt
        have h1 := hfuel hgt; simp at h1
        set ε := min (1 / 100) ((Δj - dj) / (10 * dj))
        have hεd_ge : (10 ^ 6 : ℝ) ≤ ε * dj := by
          dsimp [ε]
          rcases le_total (1 / 100 : ℝ) ((Δj - dj) / (10 * dj)) with h | h
          · rw [min_eq_left h]
            have : (10 ^ 8 : ℝ) ≤ dj := by
              have : (10 ^ 8 : ℝ) ≤ d / lam ^ 3 := by rw [le_div_iff₀ (pow_pos hlam_pos 3)]; linarith
              linarith
            linarith
          · rw [min_eq_right h]
            have hmul : (Δj - dj) / (10 * dj) * dj = (Δj - dj) / 10 := by field_simp [ne_of_gt hdj0]
            rw [hmul]; linarith
        linarith
      have hf_le : ((∑ v ∈ Wj, fj v : ℕ) : ℝ) ≤ (Wj.card : ℝ) := by
        cases hasPrev
        · simp only [Bool.false_eq_true, ↓reduceIte] at hprev; rw [hprev]; simp
        · simp only [↓reduceIte] at hprev
          have hexp : Real.exp (-(prev / 2000)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hprev.1])
          nlinarith [hprev.2.1, Nat.cast_nonneg (α := ℝ) Wj.card]
      exact ⟨Wj, Gj, inferInstance, fj, dj, hsub, hWj_ne, hle, hsupp, hdj_ge, hf_le,
        fun v hv => ⟨(hdegj v hv).1, le_trans (hdegj v hv).2 hstop⟩⟩
    | succ fuel ih =>
      intro Wj Gj _ fj dj Δj Pj prev hasPrev hsub hle hsupp hPj0 hPj1 hdj0 hdjΔ hrat hd_lb hW_lb hdegj hprev hfuel
      have hPj_ge : 1 / lam ≤ Pj := by rw [div_le_iff₀ hlam_pos]; nlinarith
      have hdj_ge : d / lam ^ 3 ≤ dj := by
        have h1 : (1 / lam) ^ 3 ≤ Pj ^ 3 := pow_le_pow_left₀ (by positivity) hPj_ge 3
        have h2 : d * (1 / lam) ^ 3 ≤ d * Pj ^ 3 := mul_le_mul_of_nonneg_left h1 (le_of_lt hd_pos)
        rw [div_pow, one_pow, mul_one_div] at h2; linarith
      have hWj_ne : Wj.Nonempty := by
        rw [← Finset.card_pos]
        have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hWne
        have hpos : (0 : ℝ) < (Wj.card : ℝ) := lt_of_lt_of_le (mul_pos hWpos (pow_pos hPj0 10)) hW_lb
        exact_mod_cast hpos
      by_cases hstop : Δj ≤ dj + 10 ^ 7
      · have hf_le : ((∑ v ∈ Wj, fj v : ℕ) : ℝ) ≤ (Wj.card : ℝ) := by
          cases hasPrev
          · simp only [Bool.false_eq_true, ↓reduceIte] at hprev; rw [hprev]; simp
          · simp only [↓reduceIte] at hprev
            have hexp : Real.exp (-(prev / 2000)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hprev.1])
            nlinarith [hprev.2.1, Nat.cast_nonneg (α := ℝ) Wj.card]
        exact ⟨Wj, Gj, inferInstance, fj, dj, hsub, hWj_ne, hle, hsupp, hdj_ge, hf_le,
          fun v hv => ⟨(hdegj v hv).1, le_trans (hdegj v hv).2 hstop⟩⟩
      · push Not at hstop
        let ε : ℝ := min (1 / 100) ((Δj - dj) / (10 * dj))
        have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
        have hε1 : ε ≤ 1 / 100 := min_le_left _ _
        have hΔ_ge : (1 + 10 * ε) * dj ≤ Δj := by
          have h1 : ε ≤ (Δj - dj) / (10 * dj) := min_le_right _ _
          have h2 : ε * (10 * dj) ≤ Δj - dj := (le_div_iff₀ (by linarith)).mp h1
          linarith
        have hεd_ge : (10 ^ 6 : ℝ) ≤ ε * dj := by
          dsimp [ε]
          rcases le_total (1 / 100 : ℝ) ((Δj - dj) / (10 * dj)) with h | h
          · rw [min_eq_left h]
            have : (10 ^ 8 : ℝ) ≤ dj := by
              have : (10 ^ 8 : ℝ) ≤ d / lam ^ 3 := by rw [le_div_iff₀ (pow_pos hlam_pos 3)]; linarith
              linarith
            linarith
          · rw [min_eq_right h]
            have hmul : (Δj - dj) / (10 * dj) * dj = (Δj - dj) / 10 := by field_simp [ne_of_gt hdj0]
            rw [hmul]; linarith
        -- Apply `cjmm_one_step`!
        obtain ⟨W', G', _, f', hW'sub, hG'le, hG'supp, hW'card, hf'sum, hdeg'⟩ :=
          cjmm_one_step Wj hWj_ne Gj hsupp fj ε dj Δj hε0 hε1 hεd_ge hΔ_ge hdegj
        let d' : ℝ := (1 - 5 / 4 * ε) * dj
        let Δ' : ℝ := (1 - 7 / 4 * ε) * Δj
        let P' : ℝ := Pj * (1 - ε / 2)
        have hP'0 : 0 < P' := mul_pos hPj0 (by linarith)
        have hP'1 : P' ≤ 1 := by dsimp [P']; nlinarith
        have hd'0 : 0 < d' := mul_pos (by linarith) hdj0
        have hd'Δ' : d' ≤ Δ' := by
          dsimp [d', Δ']
          have h1 : (1 - 7 / 4 * ε) * ((1 + 10 * ε) * dj) ≤ (1 - 7 / 4 * ε) * Δj :=
            mul_le_mul_of_nonneg_left hΔ_ge (by linarith)
          nlinarith
        have hrat' : Δ' ≤ lam * P' * d' := by
          dsimp [d', Δ', P']
          have h1 : 1 - 7 / 4 * ε ≤ (1 - ε / 2) * (1 - 5 / 4 * ε) := by nlinarith
          have h2 : (1 - 7 / 4 * ε) * Δj ≤ (1 - 7 / 4 * ε) * (lam * Pj * dj) :=
            mul_le_mul_of_nonneg_left hrat (by linarith)
          have h3 : (1 - 7 / 4 * ε) * (lam * Pj * dj) ≤ (1 - ε / 2) * (1 - 5 / 4 * ε) * (lam * Pj * dj) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          linarith
        have hd_lb' : d * P' ^ 3 ≤ d' := by
          dsimp [d', P']
          have h1 : (1 - ε / 2) ^ 3 ≤ 1 - 5 / 4 * ε := by nlinarith [sq_nonneg ε]
          rw [mul_pow]
          have h2 : d * Pj ^ 3 * (1 - ε / 2) ^ 3 ≤ dj * (1 - 5 / 4 * ε) :=
            mul_le_mul hd_lb h1 (pow_nonneg (by linarith) 3) (le_of_lt hdj0)
          linarith
        have hW_lb' : (W.card : ℝ) * P' ^ 10 ≤ (W'.card : ℝ) := by
          dsimp [P']
          have h10 : (1 - ε / 2) ^ 10 ≤ 1 - 4 * ε := by
            have h2 : (1 - ε / 2) ^ 2 ≤ 1 - 9 / 10 * ε := by nlinarith only [hε0, hε1]
            have h4 : ((1 - ε / 2) ^ 2) ^ 2 ≤ (1 - 9 / 10 * ε) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) h2 2
            have h4' : (1 - ε / 2) ^ 4 ≤ 1 - 179 / 100 * ε := by
              have hr : (1 - ε / 2) ^ 4 = ((1 - ε / 2) ^ 2) ^ 2 := by ring
              nlinarith only [h4, hr, hε0, hε1]
            have h5 : (1 - ε / 2) ^ 5 ≤ 1 - 9 / 4 * ε := by
              have hr : (1 - ε / 2) ^ 5 = (1 - ε / 2) ^ 4 * (1 - ε / 2) := by ring
              nlinarith only [h4', hr, hε0, hε1]
            have h5sq : ((1 - ε / 2) ^ 5) ^ 2 ≤ (1 - 9 / 4 * ε) ^ 2 :=
              pow_le_pow_left₀ (pow_nonneg (by linarith only [hε1]) 5) h5 2
            have hr10 : (1 - ε / 2) ^ 10 = ((1 - ε / 2) ^ 5) ^ 2 := by ring
            nlinarith only [h5sq, hr10, hε0, hε1]
          rw [mul_pow]
          have h2 : (W.card : ℝ) * Pj ^ 10 * (1 - ε / 2) ^ 10 ≤ (Wj.card : ℝ) * (1 - 4 * ε) :=
            mul_le_mul hW_lb h10 (pow_nonneg (by linarith) 10) (Nat.cast_nonneg _)
          linarith
        -- Decay: `ε' * d' ≤ (99/100) * (ε * dj)`!
        have hdecay : Δ' > d' + 10 ^ 7 → min (1 / 100) ((Δ' - d') / (10 * d')) * d' ≤ (99 / 100) * (ε * dj) := by
          intro _
          rcases le_total (1 / 100 : ℝ) ((Δj - dj) / (10 * dj)) with h | h
          · have hε_eq : ε = 1 / 100 := min_eq_left h
            have hmin_le : min (1 / 100) ((Δ' - d') / (10 * d')) ≤ 1 / 100 := min_le_left _ _
            have hmul := mul_le_mul_of_nonneg_right hmin_le (le_of_lt hd'0)
            have hd'_val : d' = (1 - 5 / 4 * (1 / 100 : ℝ)) * dj := by dsimp only [d']; rw [hε_eq]
            have hεdj : ε * dj = (1 / 100 : ℝ) * dj := by rw [hε_eq]
            linarith only [hmul, hd'_val, hεdj, hdj0]
          · have hε_eq : ε = (Δj - dj) / (10 * dj) := min_eq_right h
            have hΔ_eq' : Δj = (1 + 10 * ε) * dj := by
              rw [hε_eq]; field_simp [ne_of_gt hdj0]; ring
            have hrat_step : (Δ' - d') / (10 * d') ≤ (99 / 100) * ε := by
              rw [div_le_iff₀ (by linarith)]
              dsimp [d', Δ']; rw [hΔ_eq']; nlinarith
            have hmin_le : min (1 / 100) ((Δ' - d') / (10 * d')) ≤ (99 / 100) * ε :=
              le_trans (min_le_right _ _) hrat_step
            have hd'_le : d' ≤ dj := by dsimp [d']; nlinarith
            have hmul := mul_le_mul hmin_le hd'_le (le_of_lt hd'0) (by positivity)
            linarith
        -- Correction sum bound: `∑ f' ≤ |W'| * exp (-ε * dj / 2000)`!
        have hf'_exp : ((∑ v ∈ W', f' v : ℕ) : ℝ) ≤ (W'.card : ℝ) * Real.exp (-(ε * dj / 2000)) := by
          have hW'half : (1 / 2 : ℝ) * (Wj.card : ℝ) ≤ (W'.card : ℝ) := by
            have : (1 / 2 : ℝ) ≤ 1 - 4 * ε := by linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) Wj.card]
          set x := ε * dj
          have h2exp : 2 * Real.exp (-(x / 1000)) ≤ (1 / 2) * Real.exp (-(x / 2000)) := by
            have h4 : (4 : ℝ) ≤ Real.exp (x / 2000) := by linarith [Real.add_one_le_exp (x / 2000)]
            have hsplit : Real.exp (x / 1000) = Real.exp (x / 2000) * Real.exp (x / 2000) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [Real.exp_neg, Real.exp_neg, hsplit, mul_inv]
            have hpos := Real.exp_pos (x / 2000)
            have h1 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr (le_of_lt hpos))
            rw [inv_mul_cancel₀ (ne_of_gt hpos)] at h1
            have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (le_of_lt hpos))
            linarith
          cases hasPrev
          · simp only [Bool.false_eq_true, ↓reduceIte] at hprev
            rw [hprev] at hf'sum; simp only [Nat.cast_zero, zero_add] at hf'sum
            have hW_nn : (0 : ℝ) ≤ (Wj.card : ℝ) := Nat.cast_nonneg _
            have h1 := mul_le_mul_of_nonneg_left h2exp hW_nn
            have h2 := mul_le_mul_of_nonneg_right hW'half (Real.exp_nonneg (-(x / 2000)))
            linarith only [hf'sum, h1, h2]
          · simp only [↓reduceIte] at hprev
            have hx_le : x ≤ (99 / 100) * prev := hprev.2.2 hstop
            have hprev_exp : 2 * Real.exp (-(prev / 2000)) ≤ (1 / 2) * Real.exp (-(x / 2000)) := by
              have hdiff : 4 ≤ Real.exp ((prev - x) / 2000) := by
                have h1 := Real.add_one_le_exp ((prev - x) / 2000)
                linarith
              have hsplit : Real.exp (prev / 2000) = Real.exp (x / 2000) * Real.exp ((prev - x) / 2000) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [Real.exp_neg, Real.exp_neg, hsplit, mul_inv]
              have hp1 := Real.exp_pos (x / 2000)
              have hp2 := Real.exp_pos ((prev - x) / 2000)
              have h1 := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (le_of_lt hp2))
              rw [inv_mul_cancel₀ (ne_of_gt hp2)] at h1
              have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hp1))
              linarith
            have hW_nn : (0 : ℝ) ≤ (Wj.card : ℝ) := Nat.cast_nonneg _
            have h1 := mul_le_mul_of_nonneg_left h2exp hW_nn
            have h2 := mul_le_mul_of_nonneg_left hprev_exp hW_nn
            have h3 := mul_le_mul_of_nonneg_right hW'half (Real.exp_nonneg (-(x / 2000)))
            linarith only [hf'sum, hprev.2.1, h1, h2, h3]
        have hfuel' : Δ' > d' + 10 ^ 7 → min (1 / 100) ((Δ' - d') / (10 * d')) * d' * (99 / 100) ^ fuel < 10 ^ 6 := by
          intro hgt'
          have h1 := hdecay hgt'
          have h2 := hfuel hstop
          rw [pow_succ'] at h2
          have hpow_nn : (0 : ℝ) ≤ (99 / 100 : ℝ) ^ fuel := by positivity
          have h3 : min (1 / 100) ((Δ' - d') / (10 * d')) * d' * (99 / 100) ^ fuel ≤
              ((99 / 100) * (ε * dj)) * (99 / 100) ^ fuel := mul_le_mul_of_nonneg_right h1 hpow_nn
          linarith
        exact ih W' G' f' d' Δ' P' (ε * dj) true (hW'sub.trans hsub) (le_trans hG'le hle) hG'supp
          hP'0 hP'1 hd'0 hd'Δ' hrat' hd_lb' hW_lb' hdeg' ⟨hεd_ge, hf'_exp, hdecay⟩ hfuel'
  -- Pick fuel `K` sufficiently large so `(1/100) * d * (99/100)^K < 10^6`!
  have hex_fuel : ∃ K : ℕ, (1 / 100 : ℝ) * d * (99 / 100 : ℝ) ^ K < 10 ^ 6 := by
    have hpow : ∃ K : ℕ, d < (100 / 99 : ℝ) ^ K := by
      have hgt1 : (1 : ℝ) < 100 / 99 := by norm_num
      have hlin : ∀ n : ℕ, 1 + (n : ℝ) * (1 / 99) ≤ (100 / 99 : ℝ) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          rw [pow_succ]; push_cast
          have : (1 + (m : ℝ) * (1 / 99)) * (100 / 99) ≤ (100 / 99 : ℝ) ^ m * (100 / 99) :=
            mul_le_mul_of_nonneg_right ih (by norm_num)
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
      refine ⟨Nat.ceil (99 * d) + 1, ?_⟩
      have h1 := hlin (Nat.ceil (99 * d) + 1)
      have h2 : 99 * d ≤ (Nat.ceil (99 * d) : ℝ) := Nat.le_ceil _
      push_cast at h1; linarith
    obtain ⟨K, hK⟩ := hpow
    refine ⟨K, ?_⟩
    have hinv : (99 / 100 : ℝ) ^ K = ((100 / 99 : ℝ) ^ K)⁻¹ := by
      rw [← inv_pow]; congr 1; norm_num
    rw [hinv]
    have hpos : 0 < (100 / 99 : ℝ) ^ K := by positivity
    have h1 : d * ((100 / 99 : ℝ) ^ K)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hpos]; exact hK
    linarith
  obtain ⟨K, hK⟩ := hex_fuel
  obtain ⟨W', H, _, f', d_tilde, hW'sub, hW'ne, hHle, hHsupp, hd_tilde_ge, hf'_sum, hdeg'⟩ :=
    hiter K W G (fun _ => 0) d (lam * d) 1 0 false Finset.Subset.rfl le_rfl hG_supp
      zero_lt_one le_rfl hd_pos (by nlinarith) (by ring_nf; exact le_rfl) (by simp) (by simp)
      (fun v hv => by simp [hdeg v hv]) (by simp)
      (fun _ => by
        have hmin : min (1 / 100) ((lam * d - d) / (10 * d)) ≤ 1 / 100 := min_le_left _ _
        have h1 : min (1 / 100) ((lam * d - d) / (10 * d)) * d * (99 / 100) ^ K ≤
            (1 / 100) * d * (99 / 100) ^ K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmin (le_of_lt hd_pos)) (by positivity)
        linarith)
  -- Set `d' := d_tilde - 1`: average degree of `H` on `W'` is `≥ d' ≥ d / (2 * lam^3)` and max degree `≤ d' + 10^8`!
  refine ⟨W', H, inferInstance, d_tilde - 1, hW'sub, hW'ne, hHle, hHsupp, ?_, ?_, ?_⟩
  · have hge_108 : (10 ^ 8 : ℝ) ≤ d / lam ^ 3 := by rw [le_div_iff₀ (pow_pos hlam_pos 3)]; linarith
    have hhalf : d / (2 * lam ^ 3) = (d / lam ^ 3) / 2 := by ring
    linarith
  · have hsum_ge : d_tilde * (W'.card : ℝ) ≤ ((∑ v ∈ W', H.degree v : ℕ) : ℝ) + ((∑ v ∈ W', f' v : ℕ) : ℝ) := by
      have h1 : ∑ _v ∈ W', d_tilde ≤ ∑ v ∈ W', ((H.degree v : ℝ) + (f' v : ℝ)) :=
        Finset.sum_le_sum (fun v hv => by exact_mod_cast (hdeg' v hv).1)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at h1
      push_cast; linarith
    linarith
  · intro v hv
    have h1 := (hdeg' v hv).2
    have hnn : (0 : ℝ) ≤ (f' v : ℝ) := Nat.cast_nonneg _
    linarith

/-- **CJMM Regular Subgraphs in Almost-Regular Graphs (`[CJMM24]` Theorem 1.11):**
For every `lam ≥ 1`, there exists `c > 0` (`c = 1 / (10^10 * (4 * lam)^3)`) such that
every finite graph `G` with nonempty vertex set, average degree `d`, and maximum degree `≤ lam * d`
contains an `r`-regular subgraph for every `1 ≤ r ≤ c * d`. -/
theorem regular_subgraph_in_almost_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 0 < Fintype.card V) (lam d : ℝ) (hlam : 1 ≤ lam)
    (havg : d * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ))
    (hΔ : ∀ v : V, (G.degree v : ℝ) ≤ lam * d)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : (10 ^ 11 : ℝ) * (4 * lam) ^ 3 * (r : ℝ) ≤ d) :
    HasKRegularSubgraph G r := by
  classical
  have hlam_pos : 0 < lam := by linarith
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hd_ge_10 : (10 ^ 11 : ℝ) * (4 * lam) ^ 3 ≤ d := by
    have : (10 ^ 11 : ℝ) * (4 * lam) ^ 3 * 1 ≤ (10 ^ 11 : ℝ) * (4 * lam) ^ 3 * (r : ℝ) :=
      mul_le_mul_of_nonneg_left hr_ge1 (by positivity)
    linarith
  have hd_pos : 0 < d := by
    have : (1 : ℝ) ≤ (4 * lam) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  -- Step 1: Pass to a bipartite subgraph `G₁ ≤ G` with `|E(G₁)| ≥ |E(G)| / 2`!
  obtain ⟨A, B, G₁, _, _, hG1_bip, hG1_le, hG1_edges⟩ := exists_bipartite_subgraph_half_edges G
  -- Step 2: Peel vertices of degree `< ⌊d / 4⌋` to get nonempty `W` and `G₂ ≤ G₁` with min degree `≥ d / 4`!
  let d_peel : ℕ := Nat.floor (d / 2)
  have hd_peel_pos : 1 ≤ d_peel := by
    dsimp [d_peel]; rw [Nat.le_floor_iff (by positivity)]
    have : (1 : ℝ) ≤ 4 * lam := by linarith
    have : (1 : ℝ) ≤ (4 * lam) ^ 3 := one_le_pow₀ this
    linarith
  have hG1_avg : d_peel * Fintype.card V ≤ 2 * G₁.edgeFinset.card := by
    have h1 : (d_peel : ℝ) ≤ d / 2 := Nat.floor_le (by positivity)
    have h2 : (G.edgeFinset.card : ℝ) ≤ 2 * (G₁.edgeFinset.card : ℝ) := by exact_mod_cast hG1_edges
    have h3 : (d_peel : ℝ) * (Fintype.card V : ℝ) ≤ 2 * (G₁.edgeFinset.card : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
    exact_mod_cast h3
  obtain ⟨W, G₂, _, hWne, hG2_le, hG2_supp, hG2_deg⟩ :=
    exists_min_degree_subgraph G₁ d_peel hd_peel_pos hG1_avg hV
  have hG2_min : ∀ v ∈ W, d / 4 - 1 ≤ (G₂.degree v : ℝ) := by
    intro v hv
    have h1 : (d_peel : ℝ) ≤ 2 * (G₂.degree v : ℝ) := by exact_mod_cast hG2_deg v hv
    have h2 : d / 2 - 1 < (d_peel : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hd4_ge : d / 5 ≤ d / 4 - 1 := by
    have : (1 : ℝ) ≤ (4 * lam) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  -- Step 3: Apply `cjmm_constant_diff` with `d₀ := d / 5`, `lam₀ := 5 * lam`!
  -- Check `10^8 * (5 * lam)^3 ≤ d / 5`: `5 * 10^8 * 125 * lam^3 = 6.25 * 10^10 * lam^3` vs `10^10 * 64 * lam^3 = 64 * 10^10 * lam^3`!
  have hdeg_W : ∀ v ∈ W, d / 5 ≤ (G₂.degree v : ℝ) ∧ (G₂.degree v : ℝ) ≤ (5 * lam) * (d / 5) := by
    intro v hv
    refine ⟨le_trans hd4_ge (hG2_min v hv), ?_⟩
    have h1 : (G₂.degree v : ℝ) ≤ (G.degree v : ℝ) := by
      exact_mod_cast SimpleGraph.degree_le_of_le (le_trans hG2_le hG1_le)
    have h2 := hΔ v
    linarith
  have hd0_large : (10 ^ 8 : ℝ) * (5 * lam) ^ 3 ≤ d / 5 := by
    have : (10 ^ 8 : ℝ) * (5 * lam) ^ 3 * 5 = 625 * 10 ^ 8 * lam ^ 3 := by ring
    have : (10 ^ 10 : ℝ) * (4 * lam) ^ 3 = 6400 * 10 ^ 8 * lam ^ 3 := by ring
    have : (0 : ℝ) < lam ^ 3 := pow_pos hlam_pos 3
    linarith
  obtain ⟨W', H, _, d', _, hW'ne, hH_le, hH_supp, hd'_ge, hH_sum, hH_max⟩ :=
    cjmm_constant_diff W hWne G₂ hG2_supp (5 * lam) (d / 5) (by linarith) hd0_large hdeg_W
  -- Step 4: Restrict `H` to the subtype `W'` so `Fintype.card W' = W'.card > 0`, and apply `afk_bipartite_cor`!
  let HW : SimpleGraph W' :=
    { Adj := fun u v => H.Adj u.1 v.1
      symm := ⟨fun _ _ h => H.symm.symm _ _ h⟩
      loopless := ⟨fun u h => H.loopless.irrefl u.1 h⟩ }
  have hHW_deg : ∀ u : W', HW.degree u = H.degree u.1 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v _ => v.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro v hv; exact (SimpleGraph.mem_neighborFinset H u.1 v.1).mpr ((SimpleGraph.mem_neighborFinset HW u v).mp hv)
    · intro w hw
      have hadj : H.Adj u.1 w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      exact ⟨⟨w, (hH_supp u.1 w hadj).2⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
  let AW : Finset W' := Finset.univ.filter (fun u : W' => u.1 ∈ A)
  let BW : Finset W' := Finset.univ.filter (fun u : W' => u.1 ∈ B)
  have hHW_bip : IsBipartiteOn HW AW BW := by
    refine ⟨Finset.disjoint_left.mpr (fun u h1 h2 =>
      Finset.disjoint_left.mp hG1_bip.1 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2), ?_⟩
    intro u v hadj
    rcases hG1_bip.2 u.1 v.1 (hG2_le (hH_le hadj)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  have hHW_avg : d' * (Fintype.card W' : ℝ) ≤ 2 * (HW.edgeFinset.card : ℝ) := by
    rw [Fintype.card_coe]
    have hhand := HW.sum_degrees_eq_twice_card_edges
    have hsum_eq : ∑ u : W', HW.degree u = ∑ v ∈ W', H.degree v := by
      rw [← Finset.sum_attach W' (fun v => H.degree v)]
      exact Finset.sum_congr rfl (fun u _ => hHW_deg u)
    rw [hsum_eq] at hhand
    have hhand_r : ((∑ v ∈ W', H.degree v : ℕ) : ℝ) = 2 * (HW.edgeFinset.card : ℝ) := by exact_mod_cast hhand
    linarith
  have hd'_large : 10 * (10 ^ 8 : ℝ) ≤ d' := by
    have h1 : (d / 5) / (2 * (5 * lam) ^ 3) = d / (1250 * lam ^ 3) := by ring
    have h2 : 10 * (10 ^ 8 : ℝ) * (1250 * lam ^ 3) ≤ d := by
      have h3 : (10 ^ 11 : ℝ) * (4 * lam) ^ 3 = 64000 * (10 ^ 8 : ℝ) * lam ^ 3 := by ring
      have h4 : 10 * (10 ^ 8 : ℝ) * (1250 * lam ^ 3) = 12500 * (10 ^ 8 : ℝ) * lam ^ 3 := by ring
      have hlam3 : (0 : ℝ) < lam ^ 3 := pow_pos hlam_pos 3
      linarith
    rw [h1] at hd'_ge
    have : 10 * (10 ^ 8 : ℝ) ≤ d / (1250 * lam ^ 3) := (le_div_iff₀ (by positivity)).mpr h2
    linarith
  have hr_le_d' : 5 * (10 ^ 8 : ℝ) * (r : ℝ) ≤ d' := by
    have h1 : (d / 5) / (2 * (5 * lam) ^ 3) = d / (1250 * lam ^ 3) := by ring
    rw [h1] at hd'_ge
    have h2 : 5 * (10 ^ 8 : ℝ) * (r : ℝ) * (1250 * lam ^ 3) ≤ d := by
      have h3 : 5 * (10 ^ 8 : ℝ) * (r : ℝ) * (1250 * lam ^ 3) = 6250 * (10 ^ 8 : ℝ) * lam ^ 3 * (r : ℝ) := by ring
      have h4 : (10 ^ 11 : ℝ) * (4 * lam) ^ 3 * (r : ℝ) = 64000 * (10 ^ 8 : ℝ) * lam ^ 3 * (r : ℝ) := by ring
      have hnn : (0 : ℝ) ≤ lam ^ 3 * (r : ℝ) := by positivity
      linarith
    have : 5 * (10 ^ 8 : ℝ) * (r : ℝ) ≤ d / (1250 * lam ^ 3) := (le_div_iff₀ (by positivity)).mpr h2
    linarith
  have hHW_pos : 0 < Fintype.card W' := by rw [Fintype.card_coe]; exact Finset.card_pos.mpr hW'ne
  obtain ⟨SW, K, _, hSWne, hK_le, hK_supp, hK_deg⟩ :=
    afk_bipartite_cor HW AW BW hHW_bip d' (10 ^ 8) (by norm_num) hHW_pos hHW_avg
      (fun u => by rw [hHW_deg u]; exact hH_max u.1 u.2) hd'_large r hr1 hr_le_d'
  -- Lift `(SW, K)` back to `V`!
  let S : Finset V := SW.image Subtype.val
  let K_V : SimpleGraph V :=
    { Adj := fun u v => ∃ hu : u ∈ W', ∃ hv : v ∈ W', K.Adj ⟨u, hu⟩ ⟨v, hv⟩
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ => ⟨hv, hu, K.symm.symm _ _ h⟩⟩
      loopless := ⟨fun u ⟨hu, _, h⟩ => K.loopless.irrefl ⟨u, hu⟩ h⟩ }
  refine ⟨S, K_V, inferInstance, hSWne.image _,
    fun _ _ ⟨_, _, h⟩ => hG1_le (hG2_le (hH_le (hK_le h))), ?_, ?_⟩
  · intro u v ⟨hu, hv, hadj⟩
    have ⟨h1, h2⟩ := hK_supp ⟨u, hu⟩ ⟨v, hv⟩ hadj
    exact ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩
  · intro v hvS
    rcases Finset.mem_image.mp hvS with ⟨u, huSW, rfl⟩
    rw [← hK_deg u huSW, ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw => ⟨w, ((SimpleGraph.mem_neighborFinset K_V u.1 w).mp hw).2.choose⟩) ?_ ?_ ?_
    · intro w hw
      rcases (SimpleGraph.mem_neighborFinset K_V u.1 w).mp hw with ⟨_, hwW', hadj⟩
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
    · intro w₁ _ w₂ _ heq; exact congrArg Subtype.val heq
    · intro w hw
      exact ⟨w.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨u.2, w.2, (SimpleGraph.mem_neighborFinset _ _ _).mp hw⟩, Subtype.ext rfl⟩

end JSP000176
