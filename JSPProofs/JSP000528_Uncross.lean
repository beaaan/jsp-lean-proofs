import JSPProofs.JSP000888
import JSPProofs.JSP000528_RotSys

namespace JSP000528

open JSP000888

/-!
## Part 1b-ii: Crossing Rotation Systems, Uncrossing Induction, & Crossing Lemma
-/

/-- Helper: cyclic 4-cycle structure at a degree-4 vertex of a rotation system. -/
lemma rotSys_deg4_cycle {W D : Type*} [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    (R : RotSys W D) {x : W} (hdeg : (Finset.univ.filter (fun z : D => R.src z = x)).card = 4)
    {a : D} (ha : R.src a = x) :
    ({a, R.σ a, R.σ (R.σ a), R.σ (R.σ (R.σ a))} : Finset D) =
      Finset.univ.filter (fun z : D => R.src z = x) ∧
    ({a, R.σ a, R.σ (R.σ a), R.σ (R.σ (R.σ a))} : Finset D).card = 4 ∧
    R.σ (R.σ (R.σ (R.σ a))) = a ∧
    (a ≠ R.σ a ∧ a ≠ R.σ (R.σ a) ∧ a ≠ R.σ (R.σ (R.σ a)) ∧
     R.σ a ≠ R.σ (R.σ a) ∧ R.σ a ≠ R.σ (R.σ (R.σ a)) ∧ R.σ (R.σ a) ≠ R.σ (R.σ (R.σ a))) := by
  classical
  set F : Finset D := Finset.univ.filter (fun z : D => R.src z = x)
  have hmem_F : ∀ k : ℕ, R.σ^[k] a ∈ F := by
    intro k; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    induction k with
    | zero => exact ha
    | succ k ih => rw [Function.iterate_succ_apply', R.σ_src]; exact ih
  have hper_le : ∀ p : ℕ, 0 < p → R.σ^[p] a = a → F.card ≤ p := by
    intro p hp0 hpa
    have hsub : F ⊆ (Finset.range p).image (fun k => R.σ^[k] a) := by
      intro z hz
      have hsrcz : R.src z = x := (Finset.mem_filter.mp hz).2
      obtain ⟨k, rfl⟩ := R.σ_trans a z (ha.trans hsrcz.symm)
      have hmod : ∀ m : ℕ, R.σ^[m] a = R.σ^[m % p] a := by
        intro m
        have hper_mul : ∀ q : ℕ, R.σ^[p * q] a = a := by
          intro q; induction q with
          | zero => simp
          | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hpa]
        conv_lhs => rw [(Nat.mod_add_div m p).symm, Function.iterate_add_apply, hper_mul]
      rw [hmod k]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt k hp0))
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
  have hne01 : a ≠ R.σ a := fun h => by
    have := hper_le 1 (by omega) (by simpa using h.symm); omega
  have hne02 : a ≠ R.σ (R.σ a) := fun h => by
    have := hper_le 2 (by omega) (by simpa [Function.iterate_succ_apply'] using h.symm); omega
  have hne03 : a ≠ R.σ (R.σ (R.σ a)) := fun h => by
    have := hper_le 3 (by omega) (by simpa [Function.iterate_succ_apply'] using h.symm); omega
  have hne12 : R.σ a ≠ R.σ (R.σ a) := fun h => hne01 (R.σ.injective h)
  have hne13 : R.σ a ≠ R.σ (R.σ (R.σ a)) := fun h => hne02 (R.σ.injective h)
  have hne23 : R.σ (R.σ a) ≠ R.σ (R.σ (R.σ a)) := fun h => hne12 (R.σ.injective h)
  have hcard4 : ({a, R.σ a, R.σ (R.σ a), R.σ (R.σ (R.σ a))} : Finset D).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02, hne03]),
      Finset.card_insert_of_notMem (by simp [hne12, hne13]),
      Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
  have hsub : ({a, R.σ a, R.σ (R.σ a), R.σ (R.σ (R.σ a))} : Finset D) ⊆ F := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hmem_F 0
    · exact hmem_F 1
    · exact hmem_F 2
    · exact hmem_F 3
  have hFeq : ({a, R.σ a, R.σ (R.σ a), R.σ (R.σ (R.σ a))} : Finset D) = F :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hstep4 : R.σ (R.σ (R.σ (R.σ a))) = a := by
    have hm : R.σ (R.σ (R.σ (R.σ a))) ∈ ({a, R.σ a, R.σ (R.σ a), R.σ (R.σ (R.σ a))} : Finset D) := by
      rw [hFeq]; exact hmem_F 4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · exact h
    · exact absurd (R.σ.injective h).symm hne03
    · exact absurd (R.σ.injective (R.σ.injective h)).symm hne02
    · exact absurd (R.σ.injective (R.σ.injective (R.σ.injective h))).symm hne01
  exact ⟨hFeq, hcard4, hstep4, hne01, hne02, hne03, hne12, hne13, hne23⟩

/-- Helper: at a degree-2 vertex `x` with `R.src a = x`, `R.σ (R.σ a) = a` and `R.σ a ≠ a`. -/
lemma rotSys_deg2_invol {W D : Type*} [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    (R : RotSys W D) {x : W} (hdeg : (Finset.univ.filter (fun z : D => R.src z = x)).card = 2)
    {a : D} (ha : R.src a = x) :
    ({a, R.σ a} : Finset D) = Finset.univ.filter (fun z : D => R.src z = x) ∧
    R.σ a ≠ a ∧ R.σ (R.σ a) = a := by
  classical
  set F : Finset D := Finset.univ.filter (fun z : D => R.src z = x)
  have hmem_F : ∀ k : ℕ, R.σ^[k] a ∈ F := by
    intro k; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    induction k with
    | zero => exact ha
    | succ k ih => rw [Function.iterate_succ_apply', R.σ_src]; exact ih
  have hne : R.σ a ≠ a := by
    intro h
    have hsub : F ⊆ {a} := by
      intro z hz
      obtain ⟨k, rfl⟩ := R.σ_trans a z (ha.trans (Finset.mem_filter.mp hz).2.symm)
      have hfix : ∀ m : ℕ, R.σ^[m] a = a := by
        intro m; induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih, h]
      exact Finset.mem_singleton.mpr (hfix k)
    have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
  have hsub : ({a, R.σ a} : Finset D) ⊆ F := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hmem_F 0
    · exact hmem_F 1
  have hFeq : ({a, R.σ a} : Finset D) = F :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne.symm]; omega)
  have hstep2 : R.σ (R.σ a) = a := by
    have hm : R.σ (R.σ a) ∈ ({a, R.σ a} : Finset D) := by rw [hFeq]; exact hmem_F 2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact h
    · exact absurd (R.σ.injective h) hne
  exact ⟨hFeq, hne, hstep2⟩

/-- Orientation-independent degree-4 splicing: given two opposite dart pairs `(a₁, c₁)` and
`(a₂, c₂)` at a degree-4 vertex `x` (with no self-loops at `x`), splicing `x` pairs
`α a₁ ↔ α c₂` and `α a₂ ↔ α c₁` while preserving `IsPlanar`. -/
lemma rotSys_splice_deg4_pair_opposite {W D : Type*} [Fintype W] [Fintype D]
    [DecidableEq W] [DecidableEq D]
    (R : RotSys W D) (x : W) (a₁ c₁ a₂ c₂ : D) (hP : R.IsPlanar)
    (hdeg : (Finset.univ.filter (fun z : D => R.src z = x)).card = 4)
    (ha1 : R.src a₁ = x) (ha2 : R.src a₂ = x)
    (hc1 : R.σ (R.σ a₁) = c₁) (hc2 : R.σ (R.σ a₂) = c₂)
    (hne12 : a₂ ≠ a₁) (hne12' : a₂ ≠ c₁)
    (hno_loop : ∀ z : D, R.src z = x → R.src (R.α z) ≠ x) :
    let W' := {w : W // w ≠ x}
    let D' := {z : D // R.src z ≠ x}
    ∃ R' : RotSys W' D',
      (∀ z : D', (R'.src z).1 = R.src z.1) ∧
      (∀ z : D', (R'.α z).1 =
        if z.1 = R.α a₁ then R.α c₂
        else if z.1 = R.α c₂ then R.α a₁
        else if z.1 = R.α a₂ then R.α c₁
        else if z.1 = R.α c₁ then R.α a₂
        else R.α z.1) ∧
      (∀ z : D', (R'.σ z).1 = R.σ z.1) ∧
      R'.IsPlanar := by
  classical
  intro W' D'
  obtain ⟨hF_eq, hcard4, hσ4, hne01, hne02, hne03, hne12_c, hne13, hne23⟩ := rotSys_deg4_cycle R hdeg ha1
  have ha2_mem : a₂ ∈ ({a₁, R.σ a₁, R.σ (R.σ a₁), R.σ (R.σ (R.σ a₁))} : Finset D) := by
    rw [hF_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha2_mem
  have ha2_cases : a₂ = R.σ a₁ ∨ a₂ = R.σ (R.σ (R.σ a₁)) := by
    rcases ha2_mem with h | h | h | h
    · exact absurd h hne12
    · exact Or.inl h
    · exact absurd (h.trans hc1) hne12'
    · exact Or.inr h
  rcases ha2_cases with rfl | rfl
  · -- Case 1: cyclic order `(a₁, a₂, c₁, c₂)` where `a₂ = σ a₁, c₁ = σ² a₁, c₂ = σ³ a₁`!
    have hσ_c1 : R.σ c₁ = c₂ := by rw [← hc1]; exact hc2
    have hσ_c2 : R.σ c₂ = a₁ := by rw [← hc2]; exact hσ4
    have hS_eq : ({a₁, R.σ a₁, c₁, c₂} : Finset D) = Finset.univ.filter (fun z : D => R.src z = x) := by
      rw [← hc1, ← hc2]; exact hF_eq
    have hdist : ({a₁, R.σ a₁, c₁, c₂} : Finset D).card = 4 := by rw [← hc1, ← hc2]; exact hcard4
    have hfib : ∀ z : D, R.src z = x ↔ z ∈ ({a₁, R.σ a₁, c₁, c₂} : Finset D) := by
      intro z; rw [hS_eq, Finset.mem_filter]; simp
    obtain ⟨R₀, hsrc0, hα0, hσ0, hP0⟩ := rotSys_splice_deg4_planar R x a₁ (R.σ a₁) c₁ c₂ hP
      hdist hfib rfl hc1 hσ_c1 hσ_c2 (fun z hz => hno_loop z ((hfib z).mpr hz))
    let eD : D' ≃ {z : D // z ∉ ({a₁, R.σ a₁, c₁, c₂} : Finset D)} :=
      Equiv.subtypeEquivRight (fun z => by rw [← hfib z])
    let R' : RotSys W' D' :=
      { src := fun z => R₀.src (eD z)
        α := eD.trans (R₀.α.trans eD.symm)
        α_invol := fun z => by simp [R₀.α_invol]
        α_ne := fun z h => R₀.α_ne (eD z) (by
          have := congrArg eD h; simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at this; exact this)
        σ := eD.trans (R₀.σ.trans eD.symm)
        σ_src := fun z => by
          change R₀.src (eD (eD.symm (R₀.σ (eD z)))) = R₀.src (eD z)
          rw [eD.apply_symm_apply]; exact R₀.σ_src (eD z)
        σ_trans := fun z₁ z₂ h => by
          obtain ⟨k, hk⟩ := R₀.σ_trans (eD z₁) (eD z₂) h
          refine ⟨k, ?_⟩
          have hiter : ∀ m : ℕ, (eD.trans (R₀.σ.trans eD.symm))^[m] z₁ = eD.symm (R₀.σ^[m] (eD z₁)) := by
            intro m; induction m with
            | zero => simp
            | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply' R₀.σ, ih]; simp
          rw [hiter k, hk, eD.symm_apply_apply] }
    refine ⟨R', fun z => hsrc0 (eD z), fun z => hα0 (eD z), fun z => hσ0 (eD z), ?_⟩
    exact (rotSys_isPlanar_of_iso R' R₀ (Equiv.refl W') eD (fun _ => rfl)
      (fun z => by change R₀.α (eD z) = eD (eD.symm (R₀.α (eD z))); exact (eD.apply_symm_apply _).symm)
      (fun z => by change R₀.σ (eD z) = eD (eD.symm (R₀.σ (eD z))); exact (eD.apply_symm_apply _).symm)).mpr hP0
  · -- Case 2: cyclic order `(c₂, c₁, a₂, a₁)` where `a₂ = σ³ a₁, c₁ = σ² a₁, c₂ = σ a₁`!
    have hc2_eq : c₂ = R.σ a₁ := by rw [← hc2, hσ4]
    have hS_eq : ({c₂, c₁, R.σ (R.σ (R.σ a₁)), a₁} : Finset D) =
        Finset.univ.filter (fun z : D => R.src z = x) := by
      rw [← hF_eq, hc2_eq, ← hc1]; ext z; simp; tauto
    have hdist : ({c₂, c₁, R.σ (R.σ (R.σ a₁)), a₁} : Finset D).card = 4 := by
      rw [hS_eq]; exact hdeg
    have hfib : ∀ z : D, R.src z = x ↔ z ∈ ({c₂, c₁, R.σ (R.σ (R.σ a₁)), a₁} : Finset D) := by
      intro z; rw [hS_eq, Finset.mem_filter]; simp
    have hσ_c2 : R.σ c₂ = c₁ := by rw [hc2_eq, hc1]
    have hσ_c1 : R.σ c₁ = R.σ (R.σ (R.σ a₁)) := by rw [← hc1]
    obtain ⟨R₀, hsrc0, hα0, hσ0, hP0⟩ := rotSys_splice_deg4_planar R x c₂ c₁ (R.σ (R.σ (R.σ a₁))) a₁ hP
      hdist hfib hσ_c2 hσ_c1 hσ4 hc2_eq.symm (fun z hz => hno_loop z ((hfib z).mpr hz))
    let eD : D' ≃ {z : D // z ∉ ({c₂, c₁, R.σ (R.σ (R.σ a₁)), a₁} : Finset D)} :=
      Equiv.subtypeEquivRight (fun z => by rw [← hfib z])
    let R' : RotSys W' D' :=
      { src := fun z => R₀.src (eD z)
        α := eD.trans (R₀.α.trans eD.symm)
        α_invol := fun z => by simp [R₀.α_invol]
        α_ne := fun z h => R₀.α_ne (eD z) (by
          have := congrArg eD h; simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at this; exact this)
        σ := eD.trans (R₀.σ.trans eD.symm)
        σ_src := fun z => by
          change R₀.src (eD (eD.symm (R₀.σ (eD z)))) = R₀.src (eD z)
          rw [eD.apply_symm_apply]; exact R₀.σ_src (eD z)
        σ_trans := fun z₁ z₂ h => by
          obtain ⟨k, hk⟩ := R₀.σ_trans (eD z₁) (eD z₂) h
          refine ⟨k, ?_⟩
          have hiter : ∀ m : ℕ, (eD.trans (R₀.σ.trans eD.symm))^[m] z₁ = eD.symm (R₀.σ^[m] (eD z₁)) := by
            intro m; induction m with
            | zero => simp
            | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply' R₀.σ, ih]; simp
          rw [hiter k, hk, eD.symm_apply_apply] }
    have ha1_ne_c2 : a₁ ≠ c₂ := by rw [hc2_eq]; exact hne01
    have ha2_ne_c1 : R.σ (R.σ (R.σ a₁)) ≠ c₁ := by rw [← hc1]; exact hne23.symm
    refine ⟨R', fun z => hsrc0 (eD z), fun z => ?_, fun z => hσ0 (eD z), ?_⟩
    · change (R₀.α (eD z)).1 = _
      rw [hα0 (eD z)]
      change (if z.1 = R.α c₂ then R.α a₁
        else if z.1 = R.α a₁ then R.α c₂
        else if z.1 = R.α c₁ then R.α (R.σ (R.σ (R.σ a₁)))
        else if z.1 = R.α (R.σ (R.σ (R.σ a₁))) then R.α c₁
        else R.α z.1) = _
      by_cases h1 : z.1 = R.α c₂
      · rw [h1]; have h1a : R.α c₂ ≠ R.α a₁ := fun h => ha1_ne_c2 (R.α.injective h).symm
        simp only [h1a, ↓reduceIte]
      · by_cases h2 : z.1 = R.α a₁
        · rw [h2]; have h2a : R.α a₁ ≠ R.α c₂ := fun h => ha1_ne_c2 (R.α.injective h)
          simp only [h2a, ↓reduceIte]
        · by_cases h3 : z.1 = R.α c₁
          · rw [h3]
            have h3a : R.α c₁ ≠ R.α c₂ := fun h => by rw [h3] at h1; exact h1 h
            have h3b : R.α c₁ ≠ R.α a₁ := fun h => by rw [h3] at h2; exact h2 h
            have h3c : R.α c₁ ≠ R.α (R.σ (R.σ (R.σ a₁))) := fun h => ha2_ne_c1 (R.α.injective h).symm
            simp only [h3a, h3b, h3c, ↓reduceIte]
          · by_cases h4 : z.1 = R.α (R.σ (R.σ (R.σ a₁)))
            · rw [h4]
              have h4a : R.α (R.σ (R.σ (R.σ a₁))) ≠ R.α c₂ := fun h => by rw [h4] at h1; exact h1 h
              have h4b : R.α (R.σ (R.σ (R.σ a₁))) ≠ R.α a₁ := fun h => by rw [h4] at h2; exact h2 h
              have h4c : R.α (R.σ (R.σ (R.σ a₁))) ≠ R.α c₁ := fun h => ha2_ne_c1 (R.α.injective h)
              simp only [h4a, h4b, h4c, ↓reduceIte]
            · simp only [h1, h2, h3, h4, ↓reduceIte]
    · exact (rotSys_isPlanar_of_iso R' R₀ (Equiv.refl W') eD (fun _ => rfl)
        (fun z => by change R₀.α (eD z) = eD (eD.symm (R₀.α (eD z))); exact (eD.apply_symm_apply _).symm)
        (fun z => by change R₀.σ (eD z) = eD (eD.symm (R₀.σ (eD z))); exact (eD.apply_symm_apply _).symm)).mpr hP0

/-- A straight-through trail `L : List D` in rotation system `R` from `emb u` to `emb v`
whose internal vertices are non-real vertices of degree 2 or 4 traversed straight through. -/
def IsStraightTrail {V W D : Type*} [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    (R : RotSys W D) (emb : V → W) (u v : V) (L : List D) : Prop :=
  ∃ hne : L ≠ [],
  R.src (L.head hne) = emb u ∧
  R.src (R.α (L.getLast hne)) = emb v ∧
  ∀ i (hi : i + 1 < L.length),
    let w := R.src (R.α L[i])
    w ∉ Set.range emb ∧
    R.src L[i + 1] = w ∧
    (((Finset.univ.filter (fun z : D => R.src z = w)).card = 2 ∧ L[i + 1] = R.σ (R.α L[i])) ∨
     ((Finset.univ.filter (fun z : D => R.src z = w)).card = 4 ∧ L[i + 1] = R.σ (R.σ (R.α L[i]))))

/-- Reversing a straight trail yields a straight trail between the swapped endpoints. -/
lemma isStraightTrail_reverse {V W D : Type*} [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    {R : RotSys W D} {emb : V → W} {u v : V} {L : List D} (hL : IsStraightTrail R emb u v L) :
    IsStraightTrail R emb v u (L.reverse.map R.α) := by
  rcases hL with ⟨hne, hhead, hlast, hstep⟩
  have hne' : L.reverse.map R.α ≠ [] := by simp [hne]
  refine ⟨hne', ?_, ?_, ?_⟩
  · have h1 : (L.reverse.map R.α).head hne' = R.α (L.getLast hne) := by
      rw [List.head_map, List.head_reverse]
    rw [h1]; exact hlast
  · have h1 : (L.reverse.map R.α).getLast hne' = R.α (L.head hne) := by
      rw [List.getLast_map, List.getLast_reverse]
    rw [h1, R.α_invol]; exact hhead
  · intro i hi
    have hlen : (L.reverse.map R.α).length = L.length := by simp
    have hi' : i + 1 < L.length := by omega
    set j := L.length - 2 - i
    have hj : j + 1 < L.length := by omega
    have hget1 : (L.reverse.map R.α)[i] = R.α L[j + 1] := by
      rw [List.getElem_map, List.getElem_reverse]
      have hidx : L.length - 1 - i = j + 1 := by dsimp [j]; omega
      simp only [hidx]
    have hget2 : (L.reverse.map R.α)[i + 1] = R.α L[j] := by
      rw [List.getElem_map, List.getElem_reverse]
      have hidx : L.length - 1 - (i + 1) = j := by dsimp [j]; omega
      simp only [hidx]
    rw [hget1, hget2, R.α_invol]
    obtain ⟨hnot, hsrc, hdeg⟩ := hstep j hj
    rw [hsrc]
    refine ⟨hnot, rfl, ?_⟩
    rcases hdeg with ⟨h2, hσ⟩ | ⟨h4, hσ2⟩
    · left; refine ⟨h2, ?_⟩
      have ⟨_, _, hinv⟩ := rotSys_deg2_invol R h2 (a := R.α L[j]) rfl
      rw [hσ, hinv]
    · right; refine ⟨h4, ?_⟩
      have ⟨_, _, hσ4, _⟩ := rotSys_deg4_cycle R h4 (a := R.α L[j]) rfl
      rw [hσ2, hσ4]

/-- Undirected edge-trail representation of `e : Sym2 V` in `R`. -/
def IsEdgeTrail {V W D : Type*} [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    (R : RotSys W D) (emb : V → W) (e : Sym2 V) (L : List D) : Prop :=
  ∃ u v : V, e = s(u, v) ∧ IsStraightTrail R emb u v L

/-- All degree-4 non-real vertices of a rotation system `R`. -/
def deg4NonReal {V W D : Type*} [Fintype V] [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    (R : RotSys W D) (emb : V → W) : Finset W :=
  Finset.univ.filter (fun w => w ∉ Finset.univ.image emb ∧
    (Finset.univ.filter (fun z : D => R.src z = w)).card = 4)

/-- A valid planar crossing representation of a simple graph `G` in a rotation system `R`. -/
def IsCrossingRep {V W D : Type*} [Fintype V] [Fintype W] [Fintype D]
    [DecidableEq V] [DecidableEq W] [DecidableEq D]
    (E : Finset (Sym2 V))
    (R : RotSys W D) (emb : V → W) (trail : ∀ e ∈ E, List D) : Prop :=
  R.IsPlanar ∧
  Function.Injective emb ∧
  (∀ e (he : e ∈ E), IsEdgeTrail R emb e (trail e he)) ∧
  (∀ e₁ (h1 : e₁ ∈ E) e₂ (h2 : e₂ ∈ E)
     (i : Fin (trail e₁ h1).length) (j : Fin (trail e₂ h2).length),
     s((trail e₁ h1)[i.1], R.α (trail e₁ h1)[i.1]) = s((trail e₂ h2)[j.1], R.α (trail e₂ h2)[j.1]) →
     e₁ = e₂ ∧ i.1 = j.1)

lemma sym2_val_eq_of_eq {α : Type*} {p : α → Prop} {a b c d : {x : α // p x}}
    (h : s(a, b) = s(c, d)) : s(a.1, b.1) = s(c.1, d.1) := by
  rw [Sym2.eq_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩

set_option maxHeartbeats 800000 in
/-- Single uncrossing reduction step (Subcase 1a: self-loop at `x`, `i₁ + 1 = i₂`). -/
private lemma uncross_step_self_loop {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V))
    {W D : Type} [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    (R : RotSys W D) (emb : V → W) (trail : ∀ e ∈ E, List D)
    (hrep : IsCrossingRep E R emb trail)
    (e₀ : Sym2 V) (he₀ : e₀ ∈ E) (i₁ i₂ : ℕ)
    (hi1 : i₁ + 1 < (trail e₀ he₀).length) (hi2 : i₂ + 1 < (trail e₀ he₀).length)
    (hlt12 : i₁ < i₂) (hsame : R.src (R.α (trail e₀ he₀)[i₁]) = R.src (R.α (trail e₀ he₀)[i₂]))
    (hloop : i₁ + 1 = i₂) :
    ∃ (W' D' : Type) (_ : Fintype W') (_ : Fintype D') (_ : DecidableEq W') (_ : DecidableEq D')
      (R' : RotSys W' D') (emb' : V → W') (trail' : ∀ e ∈ E, List D'),
      Fintype.card D' < Fintype.card D ∧
      IsCrossingRep E R' emb' trail' ∧
      (deg4NonReal R' emb').card ≤ (deg4NonReal R emb).card := by
  set k := Fintype.card D
  have hDk : Fintype.card D = k := rfl
  rcases hrep with ⟨hP, hemb_inj, htrails, hdisj⟩
  have hpair_ne : ∀ e₁ (h1 : e₁ ∈ E) e₂ (h2 : e₂ ∈ E)
      (i : ℕ) (hi : i < (trail e₁ h1).length) (j : ℕ) (hj : j < (trail e₂ h2).length),
      (e₁ ≠ e₂ ∨ i ≠ j) →
      (trail e₁ h1)[i] ≠ (trail e₂ h2)[j] ∧ (trail e₁ h1)[i] ≠ R.α (trail e₂ h2)[j] := by
    intro e₁ h1 e₂ h2 i hi j hj hne
    constructor
    · intro heq
      have := hdisj e₁ h1 e₂ h2 ⟨i, hi⟩ ⟨j, hj⟩ (by rw [heq])
      rcases hne with h | h
      · exact h this.1
      · exact h this.2
    · intro heq
      have := hdisj e₁ h1 e₂ h2 ⟨i, hi⟩ ⟨j, hj⟩ (by rw [heq, R.α_invol, Sym2.eq_swap])
      rcases hne with h | h
      · exact h this.1
      · exact h this.2
  set L := trail e₀ he₀
  set x := R.src (R.α L[i₁])
  rcases htrails e₀ he₀ with ⟨u₀, v₀, he₀_eq, hL_ne, hL_head, hL_last, hL_step⟩
  obtain ⟨hx_not, hsrc_i1, hdeg_i1⟩ := hL_step i₁ hi1
  obtain ⟨_, hsrc_i2, hdeg_i2⟩ := hL_step i₂ hi2
  rw [← hsame] at hsrc_i2 hdeg_i2
  -- Prove `deg_R(x) = 4` (since `α L[i₁], L[i₁+1], α L[i₂], L[i₂+1]` are 4 distinct darts at `x`!)
  have h4darts_at_x : R.src (R.α L[i₁]) = x ∧ R.src L[i₁ + 1] = x ∧
      R.src (R.α L[i₂]) = x ∧ R.src L[i₂ + 1] = x := ⟨rfl, hsrc_i1, hsame.symm, hsrc_i2⟩
  have h4_ne : ({R.α L[i₁], L[i₁ + 1], R.α L[i₂], L[i₂ + 1]} : Finset D).card = 4 := by
    have hne_01 : R.α L[i₁] ≠ L[i₁ + 1] :=
      (hpair_ne e₀ he₀ e₀ he₀ (i₁ + 1) hi1 i₁ (by omega) (Or.inr (by omega))).2.symm
    have hne_02 : R.α L[i₁] ≠ R.α L[i₂] := fun h =>
      (hpair_ne e₀ he₀ e₀ he₀ i₁ (by omega) i₂ (by omega) (Or.inr (by omega))).1 (R.α.injective h)
    have hne_03 : R.α L[i₁] ≠ L[i₂ + 1] :=
      (hpair_ne e₀ he₀ e₀ he₀ (i₂ + 1) hi2 i₁ (by omega) (Or.inr (by omega))).2.symm
    have hne_12 : L[i₁ + 1] ≠ R.α L[i₂] := by
      by_cases hloop : i₁ + 1 = i₂
      · simp only [hloop]; exact (R.α_ne L[i₂]).symm
      · exact (hpair_ne e₀ he₀ e₀ he₀ (i₁ + 1) hi1 i₂ (by omega) (Or.inr hloop)).2
    have hne_13 : L[i₁ + 1] ≠ L[i₂ + 1] :=
      (hpair_ne e₀ he₀ e₀ he₀ (i₁ + 1) hi1 (i₂ + 1) hi2 (Or.inr (by omega))).1
    have hne_23 : R.α L[i₂] ≠ L[i₂ + 1] :=
      (hpair_ne e₀ he₀ e₀ he₀ (i₂ + 1) hi2 i₂ (by omega) (Or.inr (by omega))).2.symm
    rw [Finset.card_insert_of_notMem (by simp [hne_01, hne_02, hne_03]),
      Finset.card_insert_of_notMem (by simp [hne_12, hne_13]),
      Finset.card_insert_of_notMem (by simp [hne_23]), Finset.card_singleton]
  have hdeg4 : (Finset.univ.filter (fun z : D => R.src z = x)).card = 4 := by
    have hsub : ({R.α L[i₁], L[i₁ + 1], R.α L[i₂], L[i₂ + 1]} : Finset D) ⊆
        Finset.univ.filter (fun z : D => R.src z = x) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl | rfl
      · exact h4darts_at_x.1
      · exact h4darts_at_x.2.1
      · exact h4darts_at_x.2.2.1
      · exact h4darts_at_x.2.2.2
    have hge4 : 4 ≤ (Finset.univ.filter (fun z : D => R.src z = x)).card := by
      rw [← h4_ne]; exact Finset.card_le_card hsub
    rcases hdeg_i1 with ⟨h2, _⟩ | ⟨h4, _⟩
    · change (Finset.univ.filter (fun z : D => R.src z = x)).card = 2 at h2; omega
    · exact h4
  have hfib_eq : ({R.α L[i₁], L[i₁ + 1], R.α L[i₂], L[i₂ + 1]} : Finset D) =
      Finset.univ.filter (fun z : D => R.src z = x) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl | rfl
      · exact h4darts_at_x.1
      · exact h4darts_at_x.2.1
      · exact h4darts_at_x.2.2.1
      · exact h4darts_at_x.2.2.2
    · omega
  have hσ2_1 : R.σ (R.σ (R.α L[i₁])) = L[i₁ + 1] := by
    rcases hdeg_i1 with ⟨h2, _⟩ | ⟨_, h⟩
    · change (Finset.univ.filter (fun z : D => R.src z = x)).card = 2 at h2; omega
    · exact h.symm
  have hσ2_2 : R.σ (R.σ (R.α L[i₂])) = L[i₂ + 1] := by
    rcases hdeg_i2 with ⟨h2, _⟩ | ⟨_, h⟩
    · change (Finset.univ.filter (fun z : D => R.src z = x)).card = 2 at h2; omega
    · exact h.symm
  -- Split into Subcase 1a (`i₁ + 1 = i₂`: 1-edge self-loop at `x`) vs Subcase 1b (`i₁ + 1 < i₂`)!
  set d₀ := L[i₂]
  have hd0_eq : L[i₁ + 1] = d₀ := by simp only [d₀, hloop]
  let S₀ : Finset D := {d₀, R.α d₀}
  let R' : RotSys W {z : D // z ∉ S₀} := R.deleteEdge d₀
  have hP' : R'.IsPlanar := rotSys_deleteEdge_planar R d₀ hP
  have hD'_card : Fintype.card {z : D // z ∉ S₀} < k := by
    have h1 := card_subtype_notMem S₀
    have h2 : S₀.card = 2 := Finset.card_pair (R.α_ne d₀).symm
    omega
  -- Check that no dart in any trail other than `L[i₂]` is in `S₀`!
  have hnotS0_other : ∀ e (he : e ∈ E) (j : ℕ) (hj : j < (trail e he).length),
      (e ≠ e₀ ∨ j ≠ i₂) → (trail e he)[j] ∉ S₀ := by
    intro e he j hj hne hm
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hm
    have hp := hpair_ne e he e₀ he₀ j hj i₂ (by omega) hne
    rcases hm with h | h
    · exact hp.1 h
    · exact hp.2 h
  -- Fiber at any `w ≠ x` is unchanged (since `d₀, α d₀` both have `src = x`!)
  have hsrc_d0 : R.src d₀ = x := by rw [← hd0_eq]; exact hsrc_i1
  have hsrc_ad0 : R.src (R.α d₀) = x := hsame.symm
  have hnotS0_of_src_ne : ∀ z : D, R.src z ≠ x → z ∉ S₀ := by
    intro z hz hm; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact hz hsrc_d0
    · exact hz hsrc_ad0
  have hdeg_ne : ∀ w : W, w ≠ x →
      (Finset.univ.filter (fun z : {z : D // z ∉ S₀} => R'.src z = w)).card =
      (Finset.univ.filter (fun z : D => R.src z = w)).card := by
    intro w hw
    refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz
    · intro z₁ _ z₂ _ h; exact Subtype.ext h
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact ⟨⟨z, hnotS0_of_src_ne z (hz.symm ▸ hw)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
  have hσ_ne : ∀ z : {z : D // z ∉ S₀}, R.src z.1 ≠ x → (R'.σ z).1 = R.σ z.1 := by
    intro z hz
    have h1 : R.σ z.1 ∉ S₀ := hnotS0_of_src_ne _ (by rw [R.σ_src]; exact hz)
    have hrt : returnTime R.σ S₀ z = 1 :=
      returnTime_eq_of_spec R.σ S₀ z (by omega) (by simpa using h1) (fun j hj0 hj1 => by omega)
    change (inducePerm R.σ S₀ z).1 = R.σ z.1
    simp [inducePerm, hrt]
  -- At `x`: `deg_{R'}(x) = 2` and `R'.σ ⟨R.α L[i₁], _⟩ = ⟨L[i₂+1], _⟩`!
  have ha1_notS0 : R.α L[i₁] ∉ S₀ := by
    have hp := hpair_ne e₀ he₀ e₀ he₀ i₁ (by omega) i₂ (by omega) (Or.inr (by omega))
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hp.2 (by dsimp only [d₀] at h; rw [← h, R.α_invol]), fun h => hp.1 (R.α.injective h)⟩
  have hc2_notS0 : L[i₂ + 1] ∉ S₀ := hnotS0_other e₀ he₀ (i₂ + 1) hi2 (Or.inr (by omega))
  have hdeg_x' : (Finset.univ.filter (fun z : {z : D // z ∉ S₀} => R'.src z = x)).card = 2 := by
    have heq_f : Finset.univ.filter (fun z : {z : D // z ∉ S₀} => R'.src z = x) =
        {⟨R.α L[i₁], ha1_notS0⟩, ⟨L[i₂ + 1], hc2_notS0⟩} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff]
      change R.src z.1 = x ↔ z.1 = R.α L[i₁] ∨ z.1 = L[i₂ + 1]
      constructor
      · intro hz
        have hm : z.1 ∈ ({R.α L[i₁], L[i₁ + 1], R.α L[i₂], L[i₂ + 1]} : Finset D) := by
          rw [hfib_eq]; simp [hz]
        rw [hd0_eq] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exact Or.inl h
        · exact absurd (by simp [S₀, d₀, h]) z.2
        · exact absurd (by simp [S₀, d₀, h]) z.2
        · exact Or.inr h
      · rintro (h | h)
        · rw [h]
        · rw [h]; exact hsrc_i2
    rw [heq_f, Finset.card_pair]
    intro h; exact (hpair_ne e₀ he₀ e₀ he₀ (i₂ + 1) hi2 i₁ (by omega) (Or.inr (by omega))).2 (congrArg Subtype.val h).symm
  have hσ_x' : R'.σ ⟨R.α L[i₁], ha1_notS0⟩ = ⟨L[i₂ + 1], hc2_notS0⟩ := by
    have ⟨hF2, _, _⟩ := rotSys_deg2_invol R' hdeg_x' (a := ⟨R.α L[i₁], ha1_notS0⟩) rfl
    have hmem : (⟨L[i₂ + 1], hc2_notS0⟩ : {z : D // z ∉ S₀}) ∈
        Finset.univ.filter (fun z : {z : D // z ∉ S₀} => R'.src z = x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsrc_i2⟩
    rw [← hF2, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact absurd (congrArg Subtype.val h)
        (hpair_ne e₀ he₀ e₀ he₀ (i₂ + 1) hi2 i₁ (by omega) (Or.inr (by omega))).2
    · exact h.symm
  -- Construct the shortened trail for `e₀`: drop `L[i₂]` (i.e., `L.take i₂ ++ L.drop (i₂ + 1)`)!
  let liftList : ∀ (M : List D), (∀ d ∈ M, d ∉ S₀) → List {z : D // z ∉ S₀} :=
    fun M hM => M.pmap (fun d hd => ⟨d, hd⟩) hM
  let L_short : List D := L.take i₂ ++ L.drop (i₂ + 1)
  have hL_short_notS0 : ∀ d ∈ L_short, d ∉ S₀ := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h1
      have hj_lt : j < i₂ := by simp only [List.length_take] at hj; omega
      rw [List.getElem_take]
      exact hnotS0_other e₀ he₀ j (by omega) (Or.inr (by omega))
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
      have hj_lt : i₂ + 1 + j < L.length := by simp only [List.length_drop] at hj; omega
      rw [List.getElem_drop]
      exact hnotS0_other e₀ he₀ (i₂ + 1 + j) hj_lt (Or.inr (by omega))
  let trail' : ∀ e ∈ E, List {z : D // z ∉ S₀} := fun e he =>
    if h : e = e₀ then liftList L_short hL_short_notS0
    else liftList (trail e he) (fun d hd => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
      exact hnotS0_other e he j hj (Or.inl h))
  -- Verify `IsCrossingRep E R' emb trail'`!
  have hrep' : IsCrossingRep E R' emb trail' := by
    refine ⟨hP', hemb_inj, ?_, ?_⟩
    · intro e he
      by_cases hee : e = e₀
      · cases hee
        refine ⟨u₀, v₀, he₀_eq, ?_⟩
        simp only [trail', eq_self, ↓reduceDIte]
        have hlen_s : L_short.length = L.length - 1 := by
          simp only [L_short, List.length_append, List.length_take, List.length_drop]; omega
        have hne_s : (liftList L_short hL_short_notS0) ≠ [] := by
          intro h; have := congrArg List.length h
          simp only [liftList, List.length_pmap, List.length_nil] at this; omega
        have hget_s : ∀ j (hj : j < (liftList L_short hL_short_notS0).length),
            ((liftList L_short hL_short_notS0)[j]).1 =
              if j < i₂ then L[j]'(by simp [liftList] at hj; omega)
              else L[j + 1]'(by simp [liftList] at hj; omega) := by
          intro j hj
          simp only [liftList, List.getElem_pmap, L_short]
          by_cases hlt : j < i₂
          · simp only [hlt, ↓reduceIte]
            rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
          · simp only [hlt, ↓reduceIte]
            rw [List.getElem_append_right (by simp [List.length_take]; omega), List.getElem_drop]
            congr 1; simp only [List.length_take]; omega
        refine ⟨hne_s, ?_, ?_, ?_⟩
        · rw [List.head_eq_getElem_zero]
          change R.src ((liftList L_short hL_short_notS0)[0]'(List.length_pos_of_ne_nil hne_s)).1 = emb u₀
          rw [hget_s 0 _]; simp only [show 0 < i₂ by omega, ↓reduceIte]
          rw [← List.head_eq_getElem_zero hL_ne]; exact hL_head
        · rw [List.getLast_eq_getElem hne_s]
          change R.src (R.α ((liftList L_short hL_short_notS0)[(liftList L_short hL_short_notS0).length - 1]'(by
            have := List.length_pos_of_ne_nil hne_s; omega)).1) = emb v₀
          have hnotlt : ¬ ((liftList L_short hL_short_notS0).length - 1 < i₂) := by
            simp only [liftList, List.length_pmap]; omega
          rw [hget_s _ _]; simp only [hnotlt, ↓reduceIte]
          have heq_l : L[(liftList L_short hL_short_notS0).length - 1 + 1]'(by simp only [liftList, List.length_pmap]; omega) =
              L.getLast hL_ne := by
            rw [List.getLast_eq_getElem]; congr 1; simp only [liftList, List.length_pmap]; omega
          rw [heq_l]; exact hL_last
        · intro j hj
          have hlen_p : (liftList L_short hL_short_notS0).length = L.length - 1 := by
            simp only [liftList, List.length_pmap]; exact hlen_s
          have hL_len : (trail e₀ he₀).length = L.length := rfl
          by_cases hj_eq : j = i₁
          · have hj1_val : ((liftList L_short hL_short_notS0)[j]).1 = L[i₁] := by
              rw [hget_s j (by omega)]; simp only [hj_eq, show i₁ < i₂ by omega, ↓reduceIte]
            have hj2_val : ((liftList L_short hL_short_notS0)[j + 1]).1 = L[i₂ + 1] := by
              rw [hget_s (j + 1) (by omega)]; simp only [show ¬ j + 1 < i₂ by omega, ↓reduceIte]
              have h1 : j + 1 + 1 = i₂ + 1 := by omega
              simp only [h1]
            have hw_eq : R'.src (R'.α (liftList L_short hL_short_notS0)[j]) = x := by
              change R.src (R.α ((liftList L_short hL_short_notS0)[j]).1) = x; rw [hj1_val]
            rw [hw_eq]
            refine ⟨hx_not, ?_, Or.inl ⟨hdeg_x', ?_⟩⟩
            · change R.src ((liftList L_short hL_short_notS0)[j + 1]).1 = x; rw [hj2_val]; exact hsrc_i2
            · apply Subtype.ext
              have hα_sub : R'.α (liftList L_short hL_short_notS0)[j] = ⟨R.α L[i₁], ha1_notS0⟩ :=
                Subtype.ext (by change R.α ((liftList L_short hL_short_notS0)[j]).1 = R.α L[i₁]; rw [hj1_val])
              rw [hα_sub, hσ_x', hj2_val]
          · -- `j ≠ i₁`: either `j < i₁` (both `j, j+1 < i₂`) or `j > i₁` (both `j, j+1 ≥ i₂`)!
            have hstep_idx : ∀ (idx : ℕ) (hidx_lt : idx + 1 < L.length),
                idx ≠ i₁ → idx ≠ i₂ →
                ((liftList L_short hL_short_notS0)[j]).1 = L[idx] →
                ((liftList L_short hL_short_notS0)[j + 1]).1 = L[idx + 1] →
                let w := R'.src (R'.α (liftList L_short hL_short_notS0)[j])
                w ∉ Set.range emb ∧ R'.src (liftList L_short hL_short_notS0)[j + 1] = w ∧
                (((Finset.univ.filter (fun z : {z : D // z ∉ S₀} => R'.src z = w)).card = 2 ∧
                    (liftList L_short hL_short_notS0)[j + 1] = R'.σ (R'.α (liftList L_short hL_short_notS0)[j])) ∨
                 ((Finset.univ.filter (fun z : {z : D // z ∉ S₀} => R'.src z = w)).card = 4 ∧
                    (liftList L_short hL_short_notS0)[j + 1] = R'.σ (R'.σ (R'.α (liftList L_short hL_short_notS0)[j])))) := by
              intro idx hidx_lt hne1 hne2 hv1 hv2
              obtain ⟨hnot_idx, hsrc_idx, hdeg_idx⟩ := hL_step idx hidx_lt
              have hw_ne_x : R.src (R.α L[idx]) ≠ x := by
                intro hwx
                have hmem : R.α L[idx] ∈ ({R.α L[i₁], L[i₁ + 1], R.α L[i₂], L[i₂ + 1]} : Finset D) := by
                  rw [hfib_eq]; simp [hwx]
                simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h | h | h | h
                · exact (hpair_ne e₀ he₀ e₀ he₀ idx (by omega) i₁ (by omega) (Or.inr hne1)).1 (R.α.injective h)
                · exact (hpair_ne e₀ he₀ e₀ he₀ (i₁ + 1) hi1 idx (by omega) (Or.inr (by omega))).2 h.symm
                · exact (hpair_ne e₀ he₀ e₀ he₀ idx (by omega) i₂ (by omega) (Or.inr hne2)).1 (R.α.injective h)
                · by_cases hidx_eq : idx = i₂ + 1
                  · simp only [hidx_eq] at h; exact R.α_ne L[i₂ + 1] h
                  · exact (hpair_ne e₀ he₀ e₀ he₀ (i₂ + 1) hi2 idx (by omega) (Or.inr (Ne.symm hidx_eq))).2 h.symm
              have hw_eq : R'.src (R'.α (liftList L_short hL_short_notS0)[j]) = R.src (R.α L[idx]) := by
                change R.src (R.α ((liftList L_short hL_short_notS0)[j]).1) = _; rw [hv1]
              dsimp only; rw [hw_eq]
              refine ⟨hnot_idx, ?_, ?_⟩
              · change R.src ((liftList L_short hL_short_notS0)[j + 1]).1 = _; rw [hv2]; exact hsrc_idx
              · rw [hdeg_ne _ hw_ne_x]
                have hσ1 : (R'.σ (R'.α (liftList L_short hL_short_notS0)[j])).1 = R.σ (R.α L[idx]) := by
                  rw [hσ_ne _ (by change R.src (R.α ((liftList L_short hL_short_notS0)[j]).1) ≠ x; rw [hv1]; exact hw_ne_x)]
                  change R.σ (R.α ((liftList L_short hL_short_notS0)[j]).1) = _; rw [hv1]
                rcases hdeg_idx with ⟨h2, hσ⟩ | ⟨h4, hσ2⟩
                · left; exact ⟨h2, Subtype.ext (by rw [hv2, hσ1, hσ])⟩
                · right; refine ⟨h4, Subtype.ext ?_⟩
                  have hσ2' : (R'.σ (R'.σ (R'.α (liftList L_short hL_short_notS0)[j]))).1 = R.σ (R.σ (R.α L[idx])) := by
                    rw [hσ_ne _ (by rw [hσ1, R.σ_src]; exact hw_ne_x), hσ1]
                  rw [hv2, hσ2', hσ2]
            by_cases hjlt : j < i₁
            · exact hstep_idx j (by omega) (by omega) (by omega)
                (by rw [hget_s j (by omega)]; simp only [show j < i₂ by omega, ↓reduceIte])
                (by rw [hget_s (j + 1) (by omega)]; simp only [show j + 1 < i₂ by omega, ↓reduceIte])
            · exact hstep_idx (j + 1) (by omega) (by omega) (by omega)
                (by rw [hget_s j (by omega)]; simp only [show ¬ j < i₂ by omega, ↓reduceIte])
                (by rw [hget_s (j + 1) (by omega)]; simp only [show ¬ j + 1 < i₂ by omega, ↓reduceIte])
      · -- `e ≠ e₀`: trail is unchanged (none of its internal vertices can be `x`!)
        rcases htrails e he with ⟨u, v, he_eq, hne_e, hhead_e, hlast_e, hstep_e⟩
        refine ⟨u, v, he_eq, ?_⟩
        have hnot_e : ∀ d ∈ trail e he, d ∉ S₀ := fun d hd => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd; exact hnotS0_other e he j hj (Or.inl hee)
        have htr_eq : trail' e he = liftList (trail e he) hnot_e := by simp only [trail', hee, ↓reduceDIte]
        rw [htr_eq]
        have hne_p : liftList (trail e he) hnot_e ≠ [] := by simp [liftList, hne_e]
        have hget_e : ∀ m (hm : m < (liftList (trail e he) hnot_e).length),
            ((liftList (trail e he) hnot_e)[m]).1 = (trail e he)[m]'(by simp [liftList] at hm; exact hm) := by
          intro m hm; simp only [liftList, List.getElem_pmap]
        refine ⟨hne_p, ?_, ?_, ?_⟩
        · rw [List.head_eq_getElem_zero]
          change R.src ((liftList (trail e he) hnot_e)[0]'(List.length_pos_of_ne_nil hne_p)).1 = emb u
          rw [hget_e 0 _, ← List.head_eq_getElem_zero hne_e]; exact hhead_e
        · rw [List.getLast_eq_getElem hne_p]
          change R.src (R.α ((liftList (trail e he) hnot_e)[(liftList (trail e he) hnot_e).length - 1]'(by
            have := List.length_pos_of_ne_nil hne_p; omega)).1) = emb v
          simp only [liftList, List.getElem_pmap, List.length_pmap]
          rw [← List.getLast_eq_getElem hne_e]; exact hlast_e
        · intro j hj
          have hj' : j + 1 < (trail e he).length := by simp [liftList] at hj; exact hj
          obtain ⟨hnot_j, hsrc_j, hdeg_j⟩ := hstep_e j hj'
          have hw_ne_x : R.src (R.α (trail e he)[j]) ≠ x := by
            intro hwx
            have hmem : R.α (trail e he)[j] ∈ ({R.α L[i₁], L[i₁ + 1], R.α L[i₂], L[i₂ + 1]} : Finset D) := by
              rw [hfib_eq]; simp [hwx]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h | h
            · exact (hpair_ne e he e₀ he₀ j (by omega) i₁ (by omega) (Or.inl hee)).1 (R.α.injective h)
            · exact (hpair_ne e₀ he₀ e he (i₁ + 1) hi1 j (by omega) (Or.inl (Ne.symm hee))).2 h.symm
            · exact (hpair_ne e he e₀ he₀ j (by omega) i₂ (by omega) (Or.inl hee)).1 (R.α.injective h)
            · exact (hpair_ne e₀ he₀ e he (i₂ + 1) hi2 j (by omega) (Or.inl (Ne.symm hee))).2 h.symm
          have hw_eq : R'.src (R'.α (liftList (trail e he) hnot_e)[j]) = R.src (R.α (trail e he)[j]) := by
            change R.src (R.α ((liftList (trail e he) hnot_e)[j]).1) = R.src (R.α (trail e he)[j])
            rw [hget_e j _]
          rw [hw_eq]
          refine ⟨hnot_j, ?_, ?_⟩
          · change R.src ((liftList (trail e he) hnot_e)[j + 1]).1 = R.src (R.α (trail e he)[j])
            rw [hget_e (j + 1) _]; exact hsrc_j
          · rw [hdeg_ne _ hw_ne_x]
            have hα_val : (R'.α (liftList (trail e he) hnot_e)[j]).1 = R.α (trail e he)[j] := by
              change R.α ((liftList (trail e he) hnot_e)[j]).1 = _; rw [hget_e j _]
            have hσ1 : (R'.σ (R'.α (liftList (trail e he) hnot_e)[j])).1 = R.σ (R.α (trail e he)[j]) := by
              rw [hσ_ne _ (by rw [hα_val]; exact hw_ne_x), hα_val]
            rcases hdeg_j with ⟨h2, hσ⟩ | ⟨h4, hσ2⟩
            · left; exact ⟨h2, Subtype.ext (by rw [hget_e (j + 1) _, hσ1, hσ])⟩
            · right; refine ⟨h4, Subtype.ext ?_⟩
              have hσ2' : (R'.σ (R'.σ (R'.α (liftList (trail e he) hnot_e)[j]))).1 = R.σ (R.σ (R.α (trail e he)[j])) := by
                rw [hσ_ne _ (by rw [hσ1, R.σ_src]; exact hw_ne_x), hσ1]
              rw [hget_e (j + 1) _, hσ2', hσ2]
    · -- Dart-pair disjointness of `trail'`:
      intro e₁ h1 e₂ h2 j₁ j₂ heq
      have hval : s(((trail' e₁ h1)[j₁.1]).1, R.α ((trail' e₁ h1)[j₁.1]).1) =
          s(((trail' e₂ h2)[j₂.1]).1, R.α ((trail' e₂ h2)[j₂.1]).1) := by
        exact sym2_val_eq_of_eq heq
      -- Map each `(e, j)` back to its original index in `trail e`!
      have hback : ∀ e (he : e ∈ E) (j : Fin (trail' e he).length),
          ∃ idx : Fin (trail e he).length,
            ((trail' e he)[j.1]).1 = (trail e he)[idx.1] ∧
            (e = e₀ → idx.1 = if j.1 < i₂ then j.1 else j.1 + 1) ∧
            (e ≠ e₀ → idx.1 = j.1) := by
        intro e he j
        by_cases hee : e = e₀
        · cases hee
          have hL_len : (trail e₀ he₀).length = L.length := rfl
          have hjlt : j.1 < L.length - 1 := by
            have := j.2; simp only [trail', eq_self, ↓reduceDIte, liftList, List.length_pmap, L_short,
              List.length_append, List.length_take, List.length_drop] at this; omega
          refine ⟨⟨if j.1 < i₂ then j.1 else j.1 + 1, by split_ifs <;> omega⟩, ?_, fun _ => rfl, fun h => (h rfl).elim⟩
          have hlen_tk : (L.take i₂).length = i₂ := List.length_take_of_le (by omega)
          by_cases hlt : j.1 < i₂
          · simp only [trail', eq_self, ↓reduceDIte, liftList, List.getElem_pmap, L_short, hlt, ↓reduceIte]
            rw [List.getElem_append_left (by rw [hlen_tk]; omega), List.getElem_take]
          · simp only [trail', eq_self, ↓reduceDIte, liftList, List.getElem_pmap, L_short, hlt, ↓reduceIte]
            rw [List.getElem_append_right (by rw [hlen_tk]; omega), List.getElem_drop]
            have hidx : i₂ + 1 + (j.1 - (L.take i₂).length) = j.1 + 1 := by rw [hlen_tk]; omega
            simp only [hidx]; rfl
        · refine ⟨⟨j.1, by have := j.2; simp only [trail', hee, ↓reduceDIte, liftList, List.length_pmap] at this; exact this⟩,
            by simp [trail', hee, ↓reduceDIte, liftList], fun h => (hee h).elim, fun _ => rfl⟩
      obtain ⟨idx₁, hv1, he1_0, he1_ne⟩ := hback e₁ h1 j₁
      obtain ⟨idx₂, hv2, he2_0, he2_ne⟩ := hback e₂ h2 j₂
      rw [hv1, hv2] at hval
      have ⟨he_eq, hidx_eq⟩ := hdisj e₁ h1 e₂ h2 idx₁ idx₂ hval
      subst he_eq
      refine ⟨rfl, ?_⟩
      by_cases hee : e₁ = e₀
      · have h1' := he1_0 hee; have h2' := he2_0 hee
        split_ifs at h1' h2' <;> omega
      · have h1' := he1_ne hee; have h2' := he2_ne hee; omega
  have hdeg4_le : (deg4NonReal R' emb).card ≤ (deg4NonReal R emb).card := by
    apply Finset.card_le_card
    intro w hw
    simp only [deg4NonReal, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hwx : w ≠ x := fun h => by rw [h, hdeg_x'] at hw; omega
    exact ⟨hw.1, (hdeg_ne w hwx).symm.trans hw.2⟩
  exact ⟨W, _, _, _, _, _, R', emb, trail', hD'_card, hrep', hdeg4_le⟩

set_option maxHeartbeats 800000 in
/-- Single uncrossing reduction step (Subcase 1b: splice non-loop self-crossing `i₁ + 1 < i₂`). -/
private lemma uncross_step_self_splice {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V))
    {W D : Type} [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    (R : RotSys W D) (emb : V → W) (trail : ∀ e ∈ E, List D)
    (hrep : IsCrossingRep E R emb trail)
    (e₀ : Sym2 V) (he₀ : e₀ ∈ E) (i₁ i₂ : ℕ)
    (hi1 : i₁ + 1 < (trail e₀ he₀).length) (hi2 : i₂ + 1 < (trail e₀ he₀).length)
    (hlt12 : i₁ < i₂) (hsame : R.src (R.α (trail e₀ he₀)[i₁]) = R.src (R.α (trail e₀ he₀)[i₂]))
    (hloop : ¬ i₁ + 1 = i₂) :
    ∃ (W' D' : Type) (_ : Fintype W') (_ : Fintype D') (_ : DecidableEq W') (_ : DecidableEq D')
      (R' : RotSys W' D') (emb' : V → W') (trail' : ∀ e ∈ E, List D'),
      Fintype.card D' < Fintype.card D ∧
      IsCrossingRep E R' emb' trail' ∧
      (deg4NonReal R' emb').card ≤ (deg4NonReal R emb).card := by
  set k := Fintype.card D
  have hDk : Fintype.card D = k := rfl
  rcases hrep with ⟨hP, hemb_inj, htrails, hdisj⟩
  have hpair_ne : ∀ e₁ (h1 : e₁ ∈ E) e₂ (h2 : e₂ ∈ E)
      (i : ℕ) (hi : i < (trail e₁ h1).length) (j : ℕ) (hj : j < (trail e₂ h2).length),
      (e₁ ≠ e₂ ∨ i ≠ j) →
      (trail e₁ h1)[i] ≠ (trail e₂ h2)[j] ∧ (trail e₁ h1)[i] ≠ R.α (trail e₂ h2)[j] := by
    intro e₁ h1 e₂ h2 i hi j hj hne
    constructor
    · intro heq
      have := hdisj e₁ h1 e₂ h2 ⟨i, hi⟩ ⟨j, hj⟩ (by rw [heq])
      rcases hne with h | h
      · exact h this.1
      · exact h this.2
    · intro heq
      have := hdisj e₁ h1 e₂ h2 ⟨i, hi⟩ ⟨j, hj⟩ (by rw [heq, R.α_invol, Sym2.eq_swap])
      rcases hne with h | h
      · exact h this.1
      · exact h this.2
  set L := trail e₀ he₀
  set x := R.src (R.α L[i₁])
  rcases htrails e₀ he₀ with ⟨u₀, v₀, he₀_eq, hL_ne, hL_head, hL_last, hL_step⟩
  obtain ⟨hx_not, hsrc_i1, hdeg_i1⟩ := hL_step i₁ hi1
  obtain ⟨_, hsrc_i2, hdeg_i2⟩ := hL_step i₂ hi2
  rw [← hsame] at hsrc_i2 hdeg_i2
  -- Prove `deg_R(x) = 4` (since `α L[i₁], L[i₁+1], α L[i₂], L[i₂+1]` are 4 distinct darts at `x`!)
  have h4darts_at_x : R.src (R.α L[i₁]) = x ∧ R.src L[i₁ + 1] = x ∧
      R.src (R.α L[i₂]) = x ∧ R.src L[i₂ + 1] = x := ⟨rfl, hsrc_i1, hsame.symm, hsrc_i2⟩
  have h4_ne : ({R.α L[i₁], L[i₁ + 1], R.α L[i₂], L[i₂ + 1]} : Finset D).card = 4 := by
    have hne_01 : R.α L[i₁] ≠ L[i₁ + 1] :=
      (hpair_ne e₀ he₀ e₀ he₀ (i₁ + 1) hi1 i₁ (by omega) (Or.inr (by omega))).2.symm
    have hne_02 : R.α L[i₁] ≠ R.α L[i₂] := fun h =>
      (hpair_ne e₀ he₀ e₀ he₀ i₁ (by omega) i₂ (by omega) (Or.inr (by omega))).1 (R.α.injective h)
    have hne_03 : R.α L[i₁] ≠ L[i₂ + 1] :=
      (hpair_ne e₀ he₀ e₀ he₀ (i₂ + 1) hi2 i₁ (by omega) (Or.inr (by omega))).2.symm
    have hne_12 : L[i₁ + 1] ≠ R.α L[i₂] := by
      by_cases hloop : i₁ + 1 = i₂
      · simp only [hloop]; exact (R.α_ne L[i₂]).symm
      · exact (hpair_ne e₀ he₀ e₀ he₀ (i₁ + 1) hi1 i₂ (by omega) (Or.inr hloop)).2
    have hne_13 : L[i₁ + 1] ≠ L[i₂ + 1] :=
      (hpair_ne e₀ he₀ e₀ he₀ (i₁ + 1) hi1 (i₂ + 1) hi2 (Or.inr (by omega))).1
    have hne_23 : R.α L[i₂] ≠ L[i₂ + 1] :=
      (hpair_ne e₀ he₀ e₀ he₀ (i₂ + 1) hi2 i₂ (by omega) (Or.inr (by omega))).2.symm
    rw [Finset.card_insert_of_notMem (by simp [hne_01, hne_02, hne_03]),
      Finset.card_insert_of_notMem (by simp [hne_12, hne_13]),
      Finset.card_insert_of_notMem (by simp [hne_23]), Finset.card_singleton]
  have hdeg4 : (Finset.univ.filter (fun z : D => R.src z = x)).card = 4 := by
    have hsub : ({R.α L[i₁], L[i₁ + 1], R.α L[i₂], L[i₂ + 1]} : Finset D) ⊆
        Finset.univ.filter (fun z : D => R.src z = x) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl | rfl
      · exact h4darts_at_x.1
      · exact h4darts_at_x.2.1
      · exact h4darts_at_x.2.2.1
      · exact h4darts_at_x.2.2.2
    have hge4 : 4 ≤ (Finset.univ.filter (fun z : D => R.src z = x)).card := by
      rw [← h4_ne]; exact Finset.card_le_card hsub
    rcases hdeg_i1 with ⟨h2, _⟩ | ⟨h4, _⟩
    · change (Finset.univ.filter (fun z : D => R.src z = x)).card = 2 at h2; omega
    · exact h4
  have hfib_eq : ({R.α L[i₁], L[i₁ + 1], R.α L[i₂], L[i₂ + 1]} : Finset D) =
      Finset.univ.filter (fun z : D => R.src z = x) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl | rfl
      · exact h4darts_at_x.1
      · exact h4darts_at_x.2.1
      · exact h4darts_at_x.2.2.1
      · exact h4darts_at_x.2.2.2
    · omega
  have hσ2_1 : R.σ (R.σ (R.α L[i₁])) = L[i₁ + 1] := by
    rcases hdeg_i1 with ⟨h2, _⟩ | ⟨_, h⟩
    · change (Finset.univ.filter (fun z : D => R.src z = x)).card = 2 at h2; omega
    · exact h.symm
  have hσ2_2 : R.σ (R.σ (R.α L[i₂])) = L[i₂ + 1] := by
    rcases hdeg_i2 with ⟨h2, _⟩ | ⟨_, h⟩
    · change (Finset.univ.filter (fun z : D => R.src z = x)).card = 2 at h2; omega
    · exact h.symm
  -- Split into Subcase 1a (`i₁ + 1 = i₂`: 1-edge self-loop at `x`) vs Subcase 1b (`i₁ + 1 < i₂`)!
  have hno_loop : ∀ z : D, R.src z = x → R.src (R.α z) ≠ x := by
    intro z hz hαz
    have hmem1 : z ∈ ({R.α L[i₁], L[i₁ + 1], R.α L[i₂], L[i₂ + 1]} : Finset D) := by
      rw [hfib_eq]; simp [hz]
    have hmem2 : R.α z ∈ ({R.α L[i₁], L[i₁ + 1], R.α L[i₂], L[i₂ + 1]} : Finset D) := by
      rw [hfib_eq]; simp [hαz]
    have hlt1 : i₁ < i₁ + 1 := by omega
    have hlt2 : i₁ + 1 < i₂ := by omega
    have hlt3 : i₂ < i₂ + 1 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with rfl | rfl | rfl | rfl
    · rw [R.α_invol] at hmem2
      rcases hmem2 with h | h | h | h
      · exact R.α_ne L[i₁] h.symm
      · exact (hpair_ne e₀ he₀ e₀ he₀ i₁ (by omega) (i₁ + 1) hi1 (Or.inr (by omega))).1 h
      · exact (hpair_ne e₀ he₀ e₀ he₀ i₁ (by omega) i₂ (by omega) (Or.inr (by omega))).2 h
      · exact (hpair_ne e₀ he₀ e₀ he₀ i₁ (by omega) (i₂ + 1) hi2 (Or.inr (by omega))).1 h
    · rcases hmem2 with h | h | h | h
      · exact (hpair_ne e₀ he₀ e₀ he₀ (i₁ + 1) hi1 i₁ (by omega) (Or.inr (by omega))).1 (R.α.injective h)
      · exact R.α_ne L[i₁ + 1] h
      · exact (hpair_ne e₀ he₀ e₀ he₀ (i₁ + 1) hi1 i₂ (by omega) (Or.inr (by omega))).1 (R.α.injective h)
      · exact (hpair_ne e₀ he₀ e₀ he₀ (i₂ + 1) hi2 (i₁ + 1) hi1 (Or.inr (by omega))).2 h.symm
    · rw [R.α_invol] at hmem2
      rcases hmem2 with h | h | h | h
      · exact (hpair_ne e₀ he₀ e₀ he₀ i₂ (by omega) i₁ (by omega) (Or.inr (by omega))).2 h
      · exact (hpair_ne e₀ he₀ e₀ he₀ i₂ (by omega) (i₁ + 1) hi1 (Or.inr (by omega))).1 h
      · exact R.α_ne L[i₂] h.symm
      · exact (hpair_ne e₀ he₀ e₀ he₀ i₂ (by omega) (i₂ + 1) hi2 (Or.inr (by omega))).1 h
    · rcases hmem2 with h | h | h | h
      · exact (hpair_ne e₀ he₀ e₀ he₀ (i₂ + 1) hi2 i₁ (by omega) (Or.inr (by omega))).1 (R.α.injective h)
      · exact (hpair_ne e₀ he₀ e₀ he₀ (i₁ + 1) hi1 (i₂ + 1) hi2 (Or.inr (by omega))).2 h.symm
      · exact (hpair_ne e₀ he₀ e₀ he₀ (i₂ + 1) hi2 i₂ (by omega) (Or.inr (by omega))).1 (R.α.injective h)
      · exact R.α_ne L[i₂ + 1] h
  have hne12 : R.α L[i₂] ≠ R.α L[i₁] := fun h =>
    (hpair_ne e₀ he₀ e₀ he₀ i₂ (by omega) i₁ (by omega) (Or.inr (by omega))).1 (R.α.injective h)
  have hne12' : R.α L[i₂] ≠ L[i₁ + 1] :=
    (hpair_ne e₀ he₀ e₀ he₀ (i₁ + 1) hi1 i₂ (by omega) (Or.inr (by omega))).2.symm
  obtain ⟨R', hsrc', hα', hσ', hP'⟩ := rotSys_splice_deg4_pair_opposite R x
    (R.α L[i₁]) L[i₁ + 1] (R.α L[i₂]) L[i₂ + 1] hP hdeg4 rfl hsame.symm hσ2_1 hσ2_2 hne12 hne12' hno_loop
  let W' := {w : W // w ≠ x}
  let D' := {z : D // R.src z ≠ x}
  have hD'_card : Fintype.card D' < k := by
    have h1 : Fintype.card D' + (Finset.univ.filter (fun z : D => R.src z = x)).card = Fintype.card D := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D)) (p := fun z => R.src z = x)
      have hsub : Fintype.card D' = (Finset.univ.filter (fun z : D => ¬ R.src z = x)).card :=
        Fintype.card_subtype _
      rw [Finset.card_univ] at this; omega
    omega
  let emb' : V → W' := fun v => ⟨emb v, fun h => hx_not ⟨v, h⟩⟩
  have hemb'_inj : Function.Injective emb' := fun v₁ v₂ h => hemb_inj (congrArg Subtype.val h)
  -- Every dart outside `{L[i₁+1], L[i₂+1]}` (and `R.α L[i₁], R.α L[i₂]`) has `src ≠ x`!
  have hsrc_ne_x : ∀ e (he : e ∈ E) (j : ℕ) (hj : j < (trail e he).length),
      (e = e₀ → j ≠ i₁ + 1 ∧ j ≠ i₂ + 1) → R.src (trail e he)[j] ≠ x := by
    intro e he j hj hcond hsrcx
    have hmem : (trail e he)[j] ∈ ({R.α L[i₁], L[i₁ + 1], R.α L[i₂], L[i₂ + 1]} : Finset D) := by
      rw [hfib_eq]; simp [hsrcx]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    by_cases hee : e = e₀
    · cases hee
      obtain ⟨hj1, hj2⟩ := hcond rfl
      rcases hmem with h | h | h | h
      · by_cases hji : j = i₁
        · have h1 : L[j] = L[i₁] := by simp only [hji]
          exact R.α_ne L[i₁] (h1.symm.trans h).symm
        · exact (hpair_ne e₀ he₀ e₀ he₀ j hj i₁ (by omega) (Or.inr hji)).2 h
      · exact (hpair_ne e₀ he₀ e₀ he₀ j hj (i₁ + 1) hi1 (Or.inr hj1)).1 h
      · by_cases hji : j = i₂
        · have h1 : L[j] = L[i₂] := by simp only [hji]
          exact R.α_ne L[i₂] (h1.symm.trans h).symm
        · exact (hpair_ne e₀ he₀ e₀ he₀ j hj i₂ (by omega) (Or.inr hji)).2 h
      · exact (hpair_ne e₀ he₀ e₀ he₀ j hj (i₂ + 1) hi2 (Or.inr hj2)).1 h
    · rcases hmem with h | h | h | h
      · exact (hpair_ne e he e₀ he₀ j hj i₁ (by omega) (Or.inl hee)).2 h
      · exact (hpair_ne e he e₀ he₀ j hj (i₁ + 1) hi1 (Or.inl hee)).1 h
      · exact (hpair_ne e he e₀ he₀ j hj i₂ (by omega) (Or.inl hee)).2 h
      · exact (hpair_ne e he e₀ he₀ j hj (i₂ + 1) hi2 (Or.inl hee)).1 h
  -- Also for any `e ≠ e₀` or `j ∉ {i₁, i₁+1, i₂, i₂+1}`, `R'.α z = R.α z`!
  have hα_unchanged : ∀ (z : D') (e : Sym2 V) (he : e ∈ E) (j : ℕ) (hj : j < (trail e he).length),
      z.1 = (trail e he)[j] →
      (e = e₀ → j ≠ i₁ ∧ j ≠ i₁ + 1 ∧ j ≠ i₂ ∧ j ≠ i₂ + 1) →
      (R'.α z).1 = R.α (trail e he)[j] := by
    intro z e he j hj hz hcond
    rw [hα' z, hz, R.α_invol, R.α_invol]
    have hne_a1 : (trail e he)[j] ≠ L[i₁] := by
      by_cases hee : e = e₀
      · cases hee; exact (hpair_ne e₀ he₀ e₀ he₀ j hj i₁ (by omega) (Or.inr (hcond rfl).1)).1
      · exact (hpair_ne e he e₀ he₀ j hj i₁ (by omega) (Or.inl hee)).1
    have hne_c2 : (trail e he)[j] ≠ R.α L[i₂ + 1] := by
      by_cases hee : e = e₀
      · cases hee; exact (hpair_ne e₀ he₀ e₀ he₀ j hj (i₂ + 1) hi2 (Or.inr (hcond rfl).2.2.2)).2
      · exact (hpair_ne e he e₀ he₀ j hj (i₂ + 1) hi2 (Or.inl hee)).2
    have hne_a2 : (trail e he)[j] ≠ L[i₂] := by
      by_cases hee : e = e₀
      · cases hee; exact (hpair_ne e₀ he₀ e₀ he₀ j hj i₂ (by omega) (Or.inr (hcond rfl).2.2.1)).1
      · exact (hpair_ne e he e₀ he₀ j hj i₂ (by omega) (Or.inl hee)).1
    have hne_c1 : (trail e he)[j] ≠ R.α L[i₁ + 1] := by
      by_cases hee : e = e₀
      · cases hee; exact (hpair_ne e₀ he₀ e₀ he₀ j hj (i₁ + 1) hi1 (Or.inr (hcond rfl).2.1)).2
      · exact (hpair_ne e he e₀ he₀ j hj (i₁ + 1) hi1 (Or.inl hee)).2
    simp only [hne_a1, hne_c2, hne_a2, hne_c1, ↓reduceIte]
  have hdeg_eq : ∀ w : W',
      (Finset.univ.filter (fun z : D' => R'.src z = w)).card =
      (Finset.univ.filter (fun z : D => R.src z = w.1)).card := by
    intro w
    refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact (hsrc' z).symm.trans (congrArg Subtype.val hz)
    · intro z₁ _ z₂ _ h; exact Subtype.ext h
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact ⟨⟨z, hz.symm ▸ w.2⟩, by simp [Subtype.ext_iff, hsrc', hz], rfl⟩
  -- Shortened trail for `e₀`: `L.take (i₁ + 1) ++ L.drop (i₂ + 2)` (replaces `L[i₁..i₂+1]` by `L[i₁]` whose `R'.α` is `R.α L[i₂+1]`!)
  let L_short : List D := L.take (i₁ + 1) ++ L.drop (i₂ + 2)
  have hL_short_src : ∀ d ∈ L_short, R.src d ≠ x := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h1
      have hj_lt : j < i₁ + 1 := by simp only [List.length_take] at hj; omega
      rw [List.getElem_take]
      exact hsrc_ne_x e₀ he₀ j (by omega) (fun _ => ⟨by omega, by omega⟩)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
      have hj_lt : i₂ + 2 + j < L.length := by simp only [List.length_drop] at hj; omega
      rw [List.getElem_drop]
      exact hsrc_ne_x e₀ he₀ (i₂ + 2 + j) hj_lt (fun _ => ⟨by omega, by omega⟩)
  let liftList : ∀ (M : List D), (∀ d ∈ M, R.src d ≠ x) → List D' :=
    fun M hM => M.pmap (fun d hd => ⟨d, hd⟩) hM
  let trail' : ∀ e ∈ E, List D' := fun e he =>
    if h : e = e₀ then liftList L_short hL_short_src
    else liftList (trail e he) (fun d hd => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
      exact hsrc_ne_x e he j hj (fun hc => (h hc).elim))
  -- Key splice identity: `(R'.α z).1 = R.α L[i₂ + 1]` whenever `z.1 = L[i₁]`!
  have hα_splice : ∀ z : D', z.1 = L[i₁] → (R'.α z).1 = R.α L[i₂ + 1] := by
    intro z hz; rw [hα' z, hz, R.α_invol]; simp only [↓reduceIte]
  have hrep' : IsCrossingRep E R' emb' trail' := by
    refine ⟨hP', hemb'_inj, ?_, ?_⟩
    · intro e he
      by_cases hee : e = e₀
      · cases hee
        refine ⟨u₀, v₀, he₀_eq, ?_⟩
        simp only [trail', eq_self, ↓reduceDIte]
        have hlen_s : L_short.length = (i₁ + 1) + (L.length - (i₂ + 2)) := by
          simp only [L_short, List.length_append, List.length_take, List.length_drop]; omega
        have hne_s : liftList L_short hL_short_src ≠ [] := by
          intro h; have := congrArg List.length h
          simp only [liftList, List.length_pmap, List.length_nil] at this; omega
        have hget_s : ∀ j (hj : j < (liftList L_short hL_short_src).length),
            ((liftList L_short hL_short_src)[j]).1 =
              if j ≤ i₁ then L[j]'(by simp [liftList] at hj; omega)
              else L[j + (i₂ + 1 - i₁)]'(by simp [liftList] at hj; omega) := by
          intro j hj
          simp only [liftList, List.getElem_pmap, L_short]
          by_cases hle : j ≤ i₁
          · simp only [hle, ↓reduceIte]
            rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
          · simp only [hle, ↓reduceIte]
            rw [List.getElem_append_right (by simp [List.length_take]; omega), List.getElem_drop]
            congr 1; simp only [List.length_take]; omega
        refine ⟨hne_s, ?_, ?_, ?_⟩
        · apply Subtype.ext; rw [hsrc']
          have h0 : ((liftList L_short hL_short_src).head hne_s).1 = L[0]'(List.length_pos_of_ne_nil hL_ne) := by
            rw [List.head_eq_getElem_zero, hget_s 0 _]; simp only [Nat.zero_le, ↓reduceIte]
          rw [h0, ← List.head_eq_getElem_zero hL_ne]; exact hL_head
        · apply Subtype.ext; rw [hsrc']
          rw [List.getLast_eq_getElem hne_s]
          set lastj := (liftList L_short hL_short_src).length - 1
          have hlastj_eq : lastj = i₁ + (L.length - (i₂ + 2)) := by
            simp only [lastj, liftList, List.length_pmap]; omega
          by_cases htail : i₂ + 2 = L.length
          · have hli1 : lastj = i₁ := by omega
            have hv : ((liftList L_short hL_short_src)[lastj]'(by have := List.length_pos_of_ne_nil hne_s; omega)).1 = L[i₁] := by
              rw [hget_s _ _]; simp only [hli1, le_refl, ↓reduceIte]
            rw [hα_splice _ hv]
            have heq_l : L[i₂ + 1] = L.getLast hL_ne := by
              rw [List.getLast_eq_getElem]
              have h1 : i₂ + 1 = L.length - 1 := by omega
              simp only [h1]
            rw [heq_l]; exact hL_last
          · have hgt : ¬ lastj ≤ i₁ := by omega
            have hL_len : (trail e₀ he₀).length = L.length := rfl
            have hv : ((liftList L_short hL_short_src)[lastj]'(by have := List.length_pos_of_ne_nil hne_s; omega)).1 = L[L.length - 1]'(by omega) := by
              rw [hget_s _ _]; simp only [hgt, ↓reduceIte]
              have h1 : lastj + (i₂ + 1 - i₁) = L.length - 1 := by omega
              simp only [h1]
            rw [hα_unchanged _ e₀ he₀ (L.length - 1) (by omega) hv (fun _ => ⟨by omega, by omega, by omega, by omega⟩),
              ← List.getLast_eq_getElem hL_ne]
            exact hL_last
        · intro j hj
          have hlen_p : (liftList L_short hL_short_src).length = (i₁ + 1) + (L.length - (i₂ + 2)) := by
            simp only [liftList, List.length_pmap]; exact hlen_s
          have hL_len : (trail e₀ he₀).length = L.length := rfl
          have hstep_idx : ∀ (idx : ℕ) (hidx_lt : idx + 1 < L.length),
              (R'.α (liftList L_short hL_short_src)[j]).1 = R.α L[idx] →
              ((liftList L_short hL_short_src)[j + 1]).1 = L[idx + 1] →
              let w := R'.src (R'.α (liftList L_short hL_short_src)[j])
              w ∉ Set.range emb' ∧ R'.src (liftList L_short hL_short_src)[j + 1] = w ∧
              (((Finset.univ.filter (fun z : D' => R'.src z = w)).card = 2 ∧
                  (liftList L_short hL_short_src)[j + 1] = R'.σ (R'.α (liftList L_short hL_short_src)[j])) ∨
               ((Finset.univ.filter (fun z : D' => R'.src z = w)).card = 4 ∧
                  (liftList L_short hL_short_src)[j + 1] = R'.σ (R'.σ (R'.α (liftList L_short hL_short_src)[j])))) := by
            intro idx hidx_lt hα_val hnext_val
            obtain ⟨hnot_idx, hsrc_idx, hdeg_idx⟩ := hL_step idx hidx_lt
            have hw_val : (R'.src (R'.α (liftList L_short hL_short_src)[j])).1 = R.src (R.α L[idx]) := by
              rw [hsrc', hα_val]
            dsimp only
            refine ⟨?_, ?_, ?_⟩
            · rintro ⟨v, hv⟩; apply hnot_idx; exact ⟨v, (congrArg Subtype.val hv).trans hw_val⟩
            · apply Subtype.ext; rw [hsrc', hnext_val, hw_val]; exact hsrc_idx
            · rw [hdeg_eq, hw_val]
              rcases hdeg_idx with ⟨h2, hσ⟩ | ⟨h4, hσ2⟩
              · left; exact ⟨h2, Subtype.ext (by rw [hnext_val, hσ', hα_val, hσ])⟩
              · right; exact ⟨h4, Subtype.ext (by rw [hnext_val, hσ', hσ', hα_val, hσ2])⟩
          by_cases hj1 : j < i₁
          · have hv : ((liftList L_short hL_short_src)[j]).1 = L[j] := by
              rw [hget_s j (by omega)]; simp only [show j ≤ i₁ by omega, ↓reduceIte]
            exact hstep_idx j (by omega)
              (hα_unchanged _ e₀ he₀ j (by omega) hv (fun _ => ⟨by omega, by omega, by omega, by omega⟩))
              (by rw [hget_s (j + 1) (by omega)]; simp only [show j + 1 ≤ i₁ by omega, ↓reduceIte])
          · by_cases hj2 : j = i₁
            · have hv : ((liftList L_short hL_short_src)[j]).1 = L[i₁] := by
                rw [hget_s j (by omega)]; simp only [hj2, le_refl, ↓reduceIte]
              exact hstep_idx (i₂ + 1) (by omega)
                (hα_splice _ hv)
                (by
                  rw [hget_s (j + 1) (by omega)]; simp only [show ¬ j + 1 ≤ i₁ by omega, ↓reduceIte]
                  have h1 : j + 1 + (i₂ + 1 - i₁) = i₂ + 1 + 1 := by omega
                  simp only [h1])
            · have hv : ((liftList L_short hL_short_src)[j]).1 = L[j + (i₂ + 1 - i₁)] := by
                rw [hget_s j (by omega)]; simp only [show ¬ j ≤ i₁ by omega, ↓reduceIte]
              exact hstep_idx (j + (i₂ + 1 - i₁)) (by omega)
                (hα_unchanged _ e₀ he₀ (j + (i₂ + 1 - i₁)) (by omega) hv (fun _ => ⟨by omega, by omega, by omega, by omega⟩))
                (by
                  rw [hget_s (j + 1) (by omega)]; simp only [show ¬ j + 1 ≤ i₁ by omega, ↓reduceIte]
                  have h1 : j + 1 + (i₂ + 1 - i₁) = j + (i₂ + 1 - i₁) + 1 := by omega
                  simp only [h1])
      · -- `e ≠ e₀`: every dart has `src ≠ x` and unchanged `α, σ`!
        rcases htrails e he with ⟨u, v, he_eq, hne_e, hhead_e, hlast_e, hstep_e⟩
        refine ⟨u, v, he_eq, ?_⟩
        have hsrc_e : ∀ d ∈ trail e he, R.src d ≠ x := fun d hd => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
          exact hsrc_ne_x e he j hj (fun hc => (hee hc).elim)
        simp only [trail', hee, ↓reduceDIte]
        have hne_p : liftList (trail e he) hsrc_e ≠ [] := by simp [liftList, hne_e]
        have hpos_e : 0 < (trail e he).length := List.length_pos_of_ne_nil hne_e
        refine ⟨hne_p, ?_, ?_, ?_⟩
        · apply Subtype.ext; rw [hsrc', List.head_eq_getElem_zero]
          simp only [liftList, List.getElem_pmap]
          rw [← List.head_eq_getElem_zero hne_e]; exact hhead_e
        · apply Subtype.ext; rw [hsrc']
          rw [List.getLast_eq_getElem hne_p]
          have hlen_p : (liftList (trail e he) hsrc_e).length = (trail e he).length := by simp [liftList]
          have hv : ((liftList (trail e he) hsrc_e)[(liftList (trail e he) hsrc_e).length - 1]'(by omega)).1 =
              (trail e he)[(trail e he).length - 1]'(by omega) := by
            simp only [liftList, List.getElem_pmap, List.length_pmap]
          rw [hα_unchanged _ e he ((trail e he).length - 1) (by omega) hv (fun hc => (hee hc).elim),
            ← List.getLast_eq_getElem hne_e]
          exact hlast_e
        · intro j hj
          have hj' : j + 1 < (trail e he).length := by simp [liftList] at hj; exact hj
          obtain ⟨hnot_j, hsrc_j, hdeg_j⟩ := hstep_e j hj'
          have hα_val : (R'.α (liftList (trail e he) hsrc_e)[j]).1 = R.α (trail e he)[j] :=
            hα_unchanged _ e he j (by omega) (by simp only [liftList, List.getElem_pmap]) (fun hc => (hee hc).elim)
          have hw_val : (R'.src (R'.α (liftList (trail e he) hsrc_e)[j])).1 = R.src (R.α (trail e he)[j]) := by
            rw [hsrc', hα_val]
          refine ⟨?_, ?_, ?_⟩
          · rintro ⟨v, hv⟩; apply hnot_j; exact ⟨v, (congrArg Subtype.val hv).trans hw_val⟩
          · apply Subtype.ext; rw [hsrc', hw_val]; simp only [liftList, List.getElem_pmap]; exact hsrc_j
          · rw [hdeg_eq, hw_val]
            rcases hdeg_j with ⟨h2, hσ⟩ | ⟨h4, hσ2⟩
            · left; exact ⟨h2, Subtype.ext (by rw [hσ', hα_val]; simp only [liftList, List.getElem_pmap]; exact hσ)⟩
            · right; exact ⟨h4, Subtype.ext (by rw [hσ', hσ', hα_val]; simp only [liftList, List.getElem_pmap]; exact hσ2)⟩
    · -- Dart-pair disjointness in `R'`!
      -- Notice: for EVERY dart `d = (trail' e he)[j]`:
      --   if `e = e₀ ∧ j = i₁`: `{d.1, (R'.α d).1} = {L[i₁], R.α L[i₂+1]}` (uses indices `i₁` and `i₂+1` of `e₀`, NEITHER of which is used by any other `(e', j')`!),
      --   otherwise: `{d.1, (R'.α d).1} = {(trail e he)[idx], R.α (trail e he)[idx]}` with `idx ∉ {i₁, i₁+1, i₂, i₂+1}` (when `e = e₀`)!
      intro e₁ h1 e₂ h2 j₁ j₂ heq
      have hval : s(((trail' e₁ h1)[j₁.1]).1, (R'.α (trail' e₁ h1)[j₁.1]).1) =
          s(((trail' e₂ h2)[j₂.1]).1, (R'.α (trail' e₂ h2)[j₂.1]).1) := by
        exact sym2_val_eq_of_eq heq
      -- Helper: for any `(e, j)`, both endpoints of `s(d.1, (R'.α d).1)` belong to original dart-pairs of `(e, idx)`!
      have hinfo : ∀ e (he : e ∈ E) (j : Fin (trail' e he).length),
          (e = e₀ ∧ j.1 = i₁ ∧ ((trail' e he)[j.1]).1 = L[i₁] ∧ (R'.α (trail' e he)[j.1]).1 = R.α L[i₂ + 1]) ∨
          (∃ idx : Fin (trail e he).length,
            (e ≠ e₀ ∨ (idx.1 ≠ i₁ ∧ idx.1 ≠ i₁ + 1 ∧ idx.1 ≠ i₂ ∧ idx.1 ≠ i₂ + 1)) ∧
            ((trail' e he)[j.1]).1 = (trail e he)[idx.1] ∧
            (R'.α (trail' e he)[j.1]).1 = R.α (trail e he)[idx.1] ∧
            (e = e₀ → idx.1 = if j.1 < i₁ then j.1 else j.1 + (i₂ + 1 - i₁)) ∧
            (e ≠ e₀ → idx.1 = j.1)) := by
        intro e he j
        by_cases hee : e = e₀
        · cases hee
          have hL_len : (trail e₀ he₀).length = L.length := rfl
          have hjlt : j.1 < (i₁ + 1) + (L.length - (i₂ + 2)) := by
            have := j.2; simp only [trail', eq_self, ↓reduceDIte, liftList, List.length_pmap, L_short,
              List.length_append, List.length_take, List.length_drop] at this; omega
          by_cases hji1 : j.1 = i₁
          · left
            have hv : ((trail' e₀ he)[j.1]).1 = L[i₁] := by
              have hlen_tk : (L.take (i₁ + 1)).length = i₁ + 1 := List.length_take_of_le (by omega)
              simp only [trail', eq_self, ↓reduceDIte, liftList, List.getElem_pmap, L_short]
              rw [List.getElem_append_left (by rw [hlen_tk]; omega), List.getElem_take]
              simp only [hji1]
            exact ⟨rfl, hji1, hv, hα_splice _ hv⟩
          · right
            set idx : ℕ := if j.1 < i₁ then j.1 else j.1 + (i₂ + 1 - i₁)
            have hidx_lt : idx < L.length := by dsimp [idx]; split_ifs <;> omega
            have hv : ((trail' e₀ he)[j.1]).1 = L[idx] := by
              have hlen_tk : (L.take (i₁ + 1)).length = i₁ + 1 := List.length_take_of_le (by omega)
              by_cases hlt : j.1 < i₁
              · simp only [trail', eq_self, ↓reduceDIte, liftList, List.getElem_pmap, L_short, idx, hlt, ↓reduceIte]
                rw [List.getElem_append_left (by rw [hlen_tk]; omega), List.getElem_take]
              · simp only [trail', eq_self, ↓reduceDIte, liftList, List.getElem_pmap, L_short, idx, hlt, ↓reduceIte]
                rw [List.getElem_append_right (by rw [hlen_tk]; omega), List.getElem_drop]
                have h1 : i₂ + 2 + (j.1 - (L.take (i₁ + 1)).length) = j.1 + (i₂ + 1 - i₁) := by
                  rw [hlen_tk]; omega
                simp only [h1]
            refine ⟨⟨idx, hidx_lt⟩, Or.inr ⟨by dsimp [idx]; split_ifs <;> omega,
              by dsimp [idx]; split_ifs <;> omega, by dsimp [idx]; split_ifs <;> omega,
              by dsimp [idx]; split_ifs <;> omega⟩, hv, ?_, fun _ => rfl, fun h => (h rfl).elim⟩
            exact hα_unchanged _ e₀ he idx hidx_lt hv (fun _ => ⟨by dsimp [idx]; split_ifs <;> omega,
              by dsimp [idx]; split_ifs <;> omega, by dsimp [idx]; split_ifs <;> omega,
              by dsimp [idx]; split_ifs <;> omega⟩)
        · right
          have hjlt : j.1 < (trail e he).length := by
            have := j.2; simp only [trail', hee, ↓reduceDIte, liftList, List.length_pmap] at this; exact this
          have hv : ((trail' e he)[j.1]).1 = (trail e he)[j.1] := by simp [trail', hee, ↓reduceDIte, liftList]
          refine ⟨⟨j.1, hjlt⟩, Or.inl hee, hv, ?_, fun h => (hee h).elim, fun _ => rfl⟩
          exact hα_unchanged _ e he j.1 hjlt hv (fun hc => (hee hc).elim)
      rcases hinfo e₁ h1 j₁ with ⟨he1_0, hj1, hv1, hα1⟩ | ⟨idx₁, hc1, hv1, hα1, h1_0, h1_ne⟩
      · rcases hinfo e₂ h2 j₂ with ⟨he2_0, hj2, _, _⟩ | ⟨idx₂, hc2, hv2, hα2, _, _⟩
        · exact ⟨he1_0.trans he2_0.symm, hj1.trans hj2.symm⟩
        · rw [hv1, hα1, hv2, hα2, Sym2.eq_iff] at hval
          have hL_len : (trail e₀ he₀).length = L.length := rfl
          rcases hval with ⟨ha, _⟩ | ⟨ha, _⟩
          · rcases hc2 with hee | ⟨hni1, _, _, _⟩
            · exact absurd ha (hpair_ne e₀ he₀ e₂ h2 i₁ (by omega) idx₂.1 idx₂.2 (Or.inl (Ne.symm hee))).1
            · exact absurd ha (hpair_ne e₀ he₀ e₂ h2 i₁ (by omega) idx₂.1 idx₂.2 (Or.inr (Ne.symm hni1))).1
          · rcases hc2 with hee | ⟨hni1, _, _, _⟩
            · exact absurd ha (hpair_ne e₀ he₀ e₂ h2 i₁ (by omega) idx₂.1 idx₂.2 (Or.inl (Ne.symm hee))).2
            · exact absurd ha (hpair_ne e₀ he₀ e₂ h2 i₁ (by omega) idx₂.1 idx₂.2 (Or.inr (Ne.symm hni1))).2
      · rcases hinfo e₂ h2 j₂ with ⟨he2_0, _, hv2, hα2⟩ | ⟨idx₂, _, hv2, hα2, h2_0, h2_ne⟩
        · rw [hv1, hα1, hv2, hα2, Sym2.eq_iff] at hval
          have hL_len : (trail e₀ he₀).length = L.length := rfl
          rcases hval with ⟨ha, _⟩ | ⟨_, hb⟩
          · rcases hc1 with hee | ⟨hni1, _, _, _⟩
            · exact absurd ha (hpair_ne e₁ h1 e₀ he₀ idx₁.1 idx₁.2 i₁ (by omega) (Or.inl hee)).1
            · exact absurd ha (hpair_ne e₁ h1 e₀ he₀ idx₁.1 idx₁.2 i₁ (by omega) (Or.inr hni1)).1
          · rcases hc1 with hee | ⟨hni1, _, _, _⟩
            · exact absurd hb (hpair_ne e₀ he₀ e₁ h1 i₁ (by omega) idx₁.1 idx₁.2 (Or.inl (Ne.symm hee))).2.symm
            · exact absurd hb (hpair_ne e₀ he₀ e₁ h1 i₁ (by omega) idx₁.1 idx₁.2 (Or.inr (Ne.symm hni1))).2.symm
        · rw [hv1, hα1, hv2, hα2] at hval
          have ⟨he_eq, hidx_eq⟩ := hdisj e₁ h1 e₂ h2 idx₁ idx₂ hval
          subst he_eq
          refine ⟨rfl, ?_⟩
          by_cases hee : e₁ = e₀
          · have h1' := h1_0 hee; have h2' := h2_0 hee
            split_ifs at h1' h2' <;> omega
          · have h1' := h1_ne hee; have h2' := h2_ne hee; omega
  have hdeg4_le : (deg4NonReal R' emb').card ≤ (deg4NonReal R emb).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro w hw
    simp only [Finset.mem_coe, deg4NonReal, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, not_exists] at hw ⊢
    exact ⟨fun v hv => hw.1 v (Subtype.ext hv), (hdeg_eq w).symm.trans hw.2⟩
  exact ⟨_, _, _, _, _, _, R', emb', trail', hD'_card, hrep', hdeg4_le⟩


/-- Single uncrossing reduction step for a self-crossing trail (dispatches to 1a/1b). -/
private lemma uncross_step_self {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V))
    {W D : Type} [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    (R : RotSys W D) (emb : V → W) (trail : ∀ e ∈ E, List D)
    (hrep : IsCrossingRep E R emb trail)
    (hself : ∃ e, ∃ he : e ∈ E, ∃ (i₁ i₂ : ℕ),
      ∃ (h1 : i₁ + 1 < (trail e he).length) (h2 : i₂ + 1 < (trail e he).length),
      i₁ < i₂ ∧ R.src (R.α (trail e he)[i₁]) = R.src (R.α (trail e he)[i₂])) :
    ∃ (W' D' : Type) (_ : Fintype W') (_ : Fintype D') (_ : DecidableEq W') (_ : DecidableEq D')
      (R' : RotSys W' D') (emb' : V → W') (trail' : ∀ e ∈ E, List D'),
      Fintype.card D' < Fintype.card D ∧
      IsCrossingRep E R' emb' trail' ∧
      (deg4NonReal R' emb').card ≤ (deg4NonReal R emb).card := by
  rcases hself with ⟨e₀, he₀, i₁, i₂, hi1, hi2, hlt12, hsame⟩
  by_cases hloop : i₁ + 1 = i₂
  · exact uncross_step_self_loop E R emb trail hrep e₀ he₀ i₁ i₂ hi1 hi2 hlt12 hsame hloop
  · exact uncross_step_self_splice E R emb trail hrep e₀ he₀ i₁ i₂ hi1 hi2 hlt12 hsame hloop


/-- Helper: a spliced trail `A.take (ia + 1) ++ B.drop (ib + 2)` lifted to a spliced rotation system is `IsStraightTrail`. -/
private lemma spliced_trail_isStraight {V W D : Type*} [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    (R : RotSys W D) (x : W)
    (R' : RotSys {w : W // w ≠ x} {z : D // R.src z ≠ x})
    (emb : V → W) (emb' : V → {w : W // w ≠ x}) (hemb' : ∀ v, (emb' v).1 = emb v)
    (hsrc' : ∀ z : {z : D // R.src z ≠ x}, (R'.src z).1 = R.src z.1)
    (hσ' : ∀ z : {z : D // R.src z ≠ x}, (R'.σ z).1 = R.σ z.1)
    (hdeg_eq : ∀ w : {w : W // w ≠ x},
      (Finset.univ.filter (fun z : {z : D // R.src z ≠ x} => R'.src z = w)).card =
      (Finset.univ.filter (fun z : D => R.src z = w.1)).card)
    (u v_end : V) (A B : List D) (ia ib : ℕ)
    (hia : ia + 1 < A.length) (hib : ib + 1 < B.length)
    (hM_src : ∀ d ∈ A.take (ia + 1) ++ B.drop (ib + 2), R.src d ≠ x)
    (hA_head : R.src (A.head (by intro h; simp [h] at hia)) = emb u)
    (hB_last : R.src (R.α (B.getLast (by intro h; simp [h] at hib))) = emb v_end)
    (hA_step : ∀ j (hj : j + 1 < A.length),
      let w := R.src (R.α A[j])
      w ∉ Set.range emb ∧ R.src A[j + 1] = w ∧
      (((Finset.univ.filter (fun z : D => R.src z = w)).card = 2 ∧ A[j + 1] = R.σ (R.α A[j])) ∨
       ((Finset.univ.filter (fun z : D => R.src z = w)).card = 4 ∧ A[j + 1] = R.σ (R.σ (R.α A[j])))))
    (hB_step : ∀ j (hj : j + 1 < B.length),
      let w := R.src (R.α B[j])
      w ∉ Set.range emb ∧ R.src B[j + 1] = w ∧
      (((Finset.univ.filter (fun z : D => R.src z = w)).card = 2 ∧ B[j + 1] = R.σ (R.α B[j])) ∨
       ((Finset.univ.filter (fun z : D => R.src z = w)).card = 4 ∧ B[j + 1] = R.σ (R.σ (R.α B[j])))))
    (hα_pre : ∀ (z : {z : D // R.src z ≠ x}) (j : ℕ) (hj : j < ia), z.1 = A[j] → (R'.α z).1 = R.α A[j])
    (hα_mid : ∀ (z : {z : D // R.src z ≠ x}), z.1 = A[ia] → (R'.α z).1 = R.α B[ib + 1])
    (hα_suf : ∀ (z : {z : D // R.src z ≠ x}) (j : ℕ), ib + 2 ≤ j → (hjlt : j < B.length) → z.1 = B[j] → (R'.α z).1 = R.α B[j]) :
    IsStraightTrail R' emb' u v_end ((A.take (ia + 1) ++ B.drop (ib + 2)).pmap (fun d hd => ⟨d, hd⟩) hM_src) := by
  let liftList : ∀ (M : List D), (∀ d ∈ M, R.src d ≠ x) → List {z : D // R.src z ≠ x} :=
    fun M hM => M.pmap (fun d hd => ⟨d, hd⟩) hM
  change IsStraightTrail R' emb' u v_end (liftList (A.take (ia + 1) ++ B.drop (ib + 2)) hM_src)
  set M := A.take (ia + 1) ++ B.drop (ib + 2)
  have hlen_M : M.length = (ia + 1) + (B.length - (ib + 2)) := by
    simp only [M, List.length_append, List.length_take, List.length_drop]; omega
  have hne_M : liftList M hM_src ≠ [] := by
    intro h; have := congrArg List.length h
    simp only [liftList, List.length_pmap, List.length_nil] at this; omega
  have hlen_tk : (A.take (ia + 1)).length = ia + 1 := List.length_take_of_le (by omega)
  have hget_M : ∀ j (hj : j < (liftList M hM_src).length),
      ((liftList M hM_src)[j]).1 =
        if h : j ≤ ia then A[j]'(by omega)
        else B[ib + 1 + (j - ia)]'(by simp only [liftList, List.length_pmap] at hj; omega) := by
    intro j hj
    simp only [liftList, List.getElem_pmap, M]
    by_cases hle : j ≤ ia
    · simp only [hle, ↓reduceDIte]
      rw [List.getElem_append_left (by rw [hlen_tk]; omega), List.getElem_take]
    · simp only [hle, ↓reduceDIte]
      rw [List.getElem_append_right (by rw [hlen_tk]; omega), List.getElem_drop]
      have h1 : ib + 2 + (j - (A.take (ia + 1)).length) = ib + 1 + (j - ia) := by rw [hlen_tk]; omega
      simp only [h1]
  refine ⟨hne_M, ?_, ?_, ?_⟩
  · apply Subtype.ext; rw [hsrc', hemb']
    have h0 : ((liftList M hM_src).head hne_M).1 = A[0]'(by omega) := by
      rw [List.head_eq_getElem_zero, hget_M 0 _]; simp only [Nat.zero_le, ↓reduceDIte]
    rw [h0, ← List.head_eq_getElem_zero (by intro h; simp [h] at hia)]; exact hA_head
  · apply Subtype.ext; rw [hsrc', hemb', List.getLast_eq_getElem hne_M]
    set lj := (liftList M hM_src).length - 1
    have hlj : lj = ia + (B.length - (ib + 2)) := by simp only [lj, liftList, List.length_pmap]; omega
    by_cases htail : ib + 2 = B.length
    · have hv : ((liftList M hM_src)[lj]'(by have := List.length_pos_of_ne_nil hne_M; omega)).1 = A[ia] := by
        rw [hget_M _ _]; simp only [show lj ≤ ia by omega, ↓reduceDIte]
        have h1 : lj = ia := by omega
        simp only [h1]
      rw [hα_mid _ hv]
      have heq_l : B[ib + 1] = B.getLast (by intro h; simp [h] at hib) := by
        rw [List.getLast_eq_getElem]
        have h1 : ib + 1 = B.length - 1 := by omega
        simp only [h1]
      rw [heq_l]; exact hB_last
    · have hv : ((liftList M hM_src)[lj]'(by have := List.length_pos_of_ne_nil hne_M; omega)).1 = B[B.length - 1]'(by omega) := by
        rw [hget_M _ _]; simp only [show ¬ lj ≤ ia by omega, ↓reduceDIte]
        have h1 : ib + 1 + (lj - ia) = B.length - 1 := by omega
        simp only [h1]
      rw [hα_suf _ (B.length - 1) (by omega) (by omega) hv, ← List.getLast_eq_getElem (by intro h; simp [h] at hib)]
      exact hB_last
  · intro j hj
    have hlen_p : (liftList M hM_src).length = (ia + 1) + (B.length - (ib + 2)) := by
      simp only [liftList, List.length_pmap]; exact hlen_M
    have hj_lt : j + 1 < (ia + 1) + (B.length - (ib + 2)) := by
      change j + 1 < (liftList M hM_src).length at hj; omega
    by_cases hj1 : j < ia
    · have hv1 : ((liftList M hM_src)[j]).1 = A[j] := by rw [hget_M j (by omega)]; simp only [show j ≤ ia by omega, ↓reduceDIte]
      have hv2 : ((liftList M hM_src)[j + 1]).1 = A[j + 1] := by rw [hget_M (j + 1) (by omega)]; simp only [show j + 1 ≤ ia by omega, ↓reduceDIte]
      have hα_v : (R'.α (liftList M hM_src)[j]).1 = R.α A[j] := hα_pre _ j hj1 hv1
      have hw_v : (R'.src (R'.α (liftList M hM_src)[j])).1 = R.src (R.α A[j]) := by rw [hsrc', hα_v]
      obtain ⟨hnot, hsrc_a, hdeg_a⟩ := hA_step j (by omega)
      refine ⟨fun ⟨v, hv⟩ => hnot ⟨v, (hemb' v).symm.trans ((congrArg Subtype.val hv).trans hw_v)⟩,
        Subtype.ext (by rw [hsrc', hv2, hw_v]; exact hsrc_a), ?_⟩
      rw [hdeg_eq, hw_v]
      rcases hdeg_a with ⟨h2, hσ⟩ | ⟨h4, hσ2⟩
      · left; exact ⟨h2, Subtype.ext (by rw [hv2, hσ', hα_v, hσ])⟩
      · right; exact ⟨h4, Subtype.ext (by rw [hv2, hσ', hσ', hα_v, hσ2])⟩
    · -- `j ≥ ia`: corresponds to step `idx := ib + 1 + (j - ia)` in `B`!
      set idx := ib + 1 + (j - ia)
      have hidx_lt : idx + 1 < B.length := by dsimp [idx]; omega
      have hv2 : ((liftList M hM_src)[j + 1]).1 = B[idx + 1] := by
        rw [hget_M (j + 1) (by omega)]; simp only [show ¬ j + 1 ≤ ia by omega, ↓reduceDIte]
        have h1 : ib + 1 + (j + 1 - ia) = idx + 1 := by dsimp [idx]; omega
        simp only [h1]
      have hα_v : (R'.α (liftList M hM_src)[j]).1 = R.α B[idx] := by
        by_cases hjeq : j = ia
        · have hv1 : ((liftList M hM_src)[j]).1 = A[ia] := by
            rw [hget_M j (by omega)]; simp only [hjeq, le_refl, ↓reduceDIte]
          rw [hα_mid _ hv1]
          have h1 : ib + 1 = idx := by dsimp [idx]; omega
          simp only [h1]
        · have hv1 : ((liftList M hM_src)[j]).1 = B[idx] := by
            rw [hget_M j (by omega)]; simp only [show ¬ j ≤ ia by omega, ↓reduceDIte]; rfl
          exact hα_suf _ idx (by dsimp [idx]; omega) (by omega) hv1
      have hw_v : (R'.src (R'.α (liftList M hM_src)[j])).1 = R.src (R.α B[idx]) := by rw [hsrc', hα_v]
      obtain ⟨hnot, hsrc_b, hdeg_b⟩ := hB_step idx hidx_lt
      refine ⟨fun ⟨v, hv⟩ => hnot ⟨v, (hemb' v).symm.trans ((congrArg Subtype.val hv).trans hw_v)⟩,
        Subtype.ext (by rw [hsrc', hv2, hw_v]; exact hsrc_b), ?_⟩
      rw [hdeg_eq, hw_v]
      rcases hdeg_b with ⟨h2, hσ⟩ | ⟨h4, hσ2⟩
      · left; exact ⟨h2, Subtype.ext (by rw [hv2, hσ', hα_v, hσ])⟩
      · right; exact ⟨h4, Subtype.ext (by rw [hv2, hσ', hσ', hα_v, hσ2])⟩

set_option maxHeartbeats 1200000 in
/-- Single uncrossing reduction step for two distinct adjacent edges sharing an internal crossing vertex. -/
private lemma uncross_step_adj {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V))
    {W D : Type} [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
    (R : RotSys W D) (emb : V → W) (trail : ∀ e ∈ E, List D)
    (hrep : IsCrossingRep E R emb trail)
    (_hnoself : ∀ e (he : e ∈ E) (i₁ i₂ : ℕ) (h1 : i₁ + 1 < (trail e he).length)
      (h2 : i₂ + 1 < (trail e he).length),
      R.src (R.α (trail e he)[i₁]) = R.src (R.α (trail e he)[i₂]) → i₁ = i₂)
    (hadj : ∃ e₁, ∃ h1 : e₁ ∈ E, ∃ e₂, ∃ h2 : e₂ ∈ E, e₁ ≠ e₂ ∧
      ∃ (i₁ i₂ : ℕ), ∃ (hi1 : i₁ + 1 < (trail e₁ h1).length) (hi2 : i₂ + 1 < (trail e₂ h2).length),
      R.src (R.α (trail e₁ h1)[i₁]) = R.src (R.α (trail e₂ h2)[i₂]) ∧
      ∃ u : V, u ∈ e₁ ∧ u ∈ e₂) :
    ∃ (W' D' : Type) (_ : Fintype W') (_ : Fintype D') (_ : DecidableEq W') (_ : DecidableEq D')
      (R' : RotSys W' D') (emb' : V → W') (trail' : ∀ e ∈ E, List D'),
      Fintype.card D' < Fintype.card D ∧
      IsCrossingRep E R' emb' trail' ∧
      (deg4NonReal R' emb').card ≤ (deg4NonReal R emb).card := by
  set k := Fintype.card D
  have hDk : Fintype.card D = k := rfl
  rcases hrep with ⟨hP, hemb_inj, htrails, hdisj⟩
  have hpair_ne : ∀ e₁ (h1 : e₁ ∈ E) e₂ (h2 : e₂ ∈ E)
      (i : ℕ) (hi : i < (trail e₁ h1).length) (j : ℕ) (hj : j < (trail e₂ h2).length),
      (e₁ ≠ e₂ ∨ i ≠ j) →
      (trail e₁ h1)[i] ≠ (trail e₂ h2)[j] ∧ (trail e₁ h1)[i] ≠ R.α (trail e₂ h2)[j] := by
    intro e₁ h1 e₂ h2 i hi j hj hne
    constructor
    · intro heq
      have := hdisj e₁ h1 e₂ h2 ⟨i, hi⟩ ⟨j, hj⟩ (by rw [heq])
      rcases hne with h | h
      · exact h this.1
      · exact h this.2
    · intro heq
      have := hdisj e₁ h1 e₂ h2 ⟨i, hi⟩ ⟨j, hj⟩ (by rw [heq, R.α_invol, Sym2.eq_swap])
      rcases hne with h | h
      · exact h this.1
      · exact h this.2
  rcases hadj with ⟨e₁, he1, e₂, he2, hne12_e, i₁₀, i₂₀, hi1₀, hi2₀, hsame₀, u, hu1, hu2⟩
  -- Orient `L₁` (`u → v`) and `L₂` (`u → w`) by reversing if necessary!
  have horient : ∀ e (he : e ∈ E) (i₀ : ℕ) (hi₀ : i₀ + 1 < (trail e he).length),
      u ∈ e → ∃ (v : V) (L : List D) (i : ℕ) (hi : i + 1 < L.length),
        e = s(u, v) ∧ IsStraightTrail R emb u v L ∧
        R.src (R.α L[i]) = R.src (R.α (trail e he)[i₀]) ∧
        L.length = (trail e he).length ∧
        (L = trail e he ∨ L = (trail e he).reverse.map R.α) := by
    intro e he i₀ hi₀ hue
    rcases htrails e he with ⟨a, b, he_ab, hst⟩
    rw [he_ab, Sym2.mem_iff] at hue
    rcases hue with rfl | rfl
    · exact ⟨b, trail e he, i₀, hi₀, he_ab, hst, rfl, rfl, Or.inl rfl⟩
    · refine ⟨a, (trail e he).reverse.map R.α, (trail e he).length - 2 - i₀,
        by simp only [List.length_map, List.length_reverse]; omega,
        by rw [he_ab, Sym2.eq_swap], isStraightTrail_reverse hst, ?_, by simp, Or.inr rfl⟩
      rw [List.getElem_map, List.getElem_reverse, R.α_invol]
      have hidx : (trail e he).length - 1 - ((trail e he).length - 2 - i₀) = i₀ + 1 := by omega
      simp only [hidx]
      exact (hst.2.2.2 i₀ hi₀).2.1
  obtain ⟨v₁, L₁, i₁, hi1, he1_eq, hst1, hsame1, hlen1, hL1_or⟩ := horient e₁ he1 i₁₀ hi1₀ hu1
  obtain ⟨v₂, L₂, i₂, hi2, he2_eq, hst2, hsame2, hlen2, hL2_or⟩ := horient e₂ he2 i₂₀ hi2₀ hu2
  set x := R.src (R.α L₁[i₁])
  have hsame : R.src (R.α L₂[i₂]) = x := hsame2.trans (hsame₀.symm.trans hsame1.symm)
  -- Helper: dart-pair correspondence back to `trail e₁` / `trail e₂`!
  have hL1_pair : ∀ j (hj : j < L₁.length), ∃ j' : Fin (trail e₁ he1).length,
      s(L₁[j], R.α L₁[j]) = s((trail e₁ he1)[j'.1], R.α (trail e₁ he1)[j'.1]) ∧
      (∀ k (hk : k < L₁.length), j ≠ k → s(L₁[j], R.α L₁[j]) ≠ s(L₁[k], R.α L₁[k])) := by
    intro j hj
    rcases hL1_or with rfl | hrev
    · refine ⟨⟨j, hj⟩, rfl, fun k hk hjk heq => hjk (hdisj e₁ he1 e₁ he1 ⟨j, hj⟩ ⟨k, hk⟩ heq).2⟩
    · have hj' : (trail e₁ he1).length - 1 - j < (trail e₁ he1).length := by omega
      refine ⟨⟨(trail e₁ he1).length - 1 - j, hj'⟩, ?_, ?_⟩
      · simp only [hrev, List.getElem_map, List.getElem_reverse, R.α_invol, Sym2.eq_swap]
      · intro k hk hjk heq
        simp only [hrev, List.getElem_map, List.getElem_reverse, R.α_invol, Sym2.eq_swap] at heq
        have hEq := (hdisj e₁ he1 e₁ he1 ⟨(trail e₁ he1).length - 1 - j, by omega⟩
          ⟨(trail e₁ he1).length - 1 - k, by omega⟩ heq).2
        dsimp at hEq; omega
  have hL2_pair : ∀ j (hj : j < L₂.length), ∃ j' : Fin (trail e₂ he2).length,
      s(L₂[j], R.α L₂[j]) = s((trail e₂ he2)[j'.1], R.α (trail e₂ he2)[j'.1]) ∧
      (∀ k (hk : k < L₂.length), j ≠ k → s(L₂[j], R.α L₂[j]) ≠ s(L₂[k], R.α L₂[k])) := by
    intro j hj
    rcases hL2_or with rfl | hrev
    · refine ⟨⟨j, hj⟩, rfl, fun k hk hjk heq => hjk (hdisj e₂ he2 e₂ he2 ⟨j, hj⟩ ⟨k, hk⟩ heq).2⟩
    · have hj' : (trail e₂ he2).length - 1 - j < (trail e₂ he2).length := by omega
      refine ⟨⟨(trail e₂ he2).length - 1 - j, hj'⟩, ?_, ?_⟩
      · simp only [hrev, List.getElem_map, List.getElem_reverse, R.α_invol, Sym2.eq_swap]
      · intro k hk hjk heq
        simp only [hrev, List.getElem_map, List.getElem_reverse, R.α_invol, Sym2.eq_swap] at heq
        have hEq := (hdisj e₂ he2 e₂ he2 ⟨(trail e₂ he2).length - 1 - j, by omega⟩
          ⟨(trail e₂ he2).length - 1 - k, by omega⟩ heq).2
        dsimp at hEq; omega
  have hL12_disj : ∀ j₁ (hj1 : j₁ < L₁.length) j₂ (hj2 : j₂ < L₂.length),
      L₁[j₁] ≠ L₂[j₂] ∧ L₁[j₁] ≠ R.α L₂[j₂] := by
    intro j₁ hj1 j₂ hj2
    obtain ⟨p₁, hp1, _⟩ := hL1_pair j₁ hj1
    obtain ⟨p₂, hp2, _⟩ := hL2_pair j₂ hj2
    constructor
    · intro h
      have h12 : s(L₁[j₁], R.α L₁[j₁]) = s(L₂[j₂], R.α L₂[j₂]) := by rw [h]
      exact hne12_e (hdisj e₁ he1 e₂ he2 p₁ p₂ (hp1.symm.trans (h12.trans hp2))).1
    · intro h
      have h12 : s(L₁[j₁], R.α L₁[j₁]) = s(L₂[j₂], R.α L₂[j₂]) := by rw [h, R.α_invol, Sym2.eq_swap]
      exact hne12_e (hdisj e₁ he1 e₂ he2 p₁ p₂ (hp1.symm.trans (h12.trans hp2))).1
  have hL1_disj : ∀ j k (hj : j < L₁.length) (hk : k < L₁.length), j ≠ k →
      L₁[j] ≠ L₁[k] ∧ L₁[j] ≠ R.α L₁[k] := by
    intro j k hj hk hjk
    obtain ⟨_, _, huniq⟩ := hL1_pair j hj
    exact ⟨fun h => huniq k hk hjk (by rw [h]), fun h => huniq k hk hjk (by rw [h, R.α_invol, Sym2.eq_swap])⟩
  have hL2_disj : ∀ j k (hj : j < L₂.length) (hk : k < L₂.length), j ≠ k →
      L₂[j] ≠ L₂[k] ∧ L₂[j] ≠ R.α L₂[k] := by
    intro j k hj hk hjk
    obtain ⟨_, _, huniq⟩ := hL2_pair j hj
    exact ⟨fun h => huniq k hk hjk (by rw [h]), fun h => huniq k hk hjk (by rw [h, R.α_invol, Sym2.eq_swap])⟩
  obtain ⟨hx_not, hsrc_i1, hdeg_i1⟩ := hst1.2.2.2 i₁ hi1
  obtain ⟨_, hsrc_i2, hdeg_i2⟩ := hst2.2.2.2 i₂ hi2
  rw [hsame] at hsrc_i2 hdeg_i2
  -- The 4 darts `{R.α L₁[i₁], L₁[i₁+1], R.α L₂[i₂], L₂[i₂+1]}` are 4 distinct darts at `x`, so `deg(x) = 4`!
  have h4_card : ({R.α L₁[i₁], L₁[i₁ + 1], R.α L₂[i₂], L₂[i₂ + 1]} : Finset D).card = 4 := by
    have h01 : R.α L₁[i₁] ≠ L₁[i₁ + 1] := (hL1_disj (i₁ + 1) i₁ hi1 (by omega) (by omega)).2.symm
    have h02 : R.α L₁[i₁] ≠ R.α L₂[i₂] := fun h => (hL12_disj i₁ (by omega) i₂ (by omega)).1 (R.α.injective h)
    have h03 : R.α L₁[i₁] ≠ L₂[i₂ + 1] := fun h => (hL12_disj i₁ (by omega) (i₂ + 1) hi2).2 (by rw [← h, R.α_invol])
    have h12 : L₁[i₁ + 1] ≠ R.α L₂[i₂] := (hL12_disj (i₁ + 1) hi1 i₂ (by omega)).2
    have h13 : L₁[i₁ + 1] ≠ L₂[i₂ + 1] := (hL12_disj (i₁ + 1) hi1 (i₂ + 1) hi2).1
    have h23 : R.α L₂[i₂] ≠ L₂[i₂ + 1] := (hL2_disj (i₂ + 1) i₂ hi2 (by omega) (by omega)).2.symm
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hdeg4 : (Finset.univ.filter (fun z : D => R.src z = x)).card = 4 := by
    have hsub : ({R.α L₁[i₁], L₁[i₁ + 1], R.α L₂[i₂], L₂[i₂ + 1]} : Finset D) ⊆
        Finset.univ.filter (fun z : D => R.src z = x) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl | rfl
      · exact rfl
      · exact hsrc_i1
      · exact hsame
      · exact hsrc_i2
    have hge := Finset.card_le_card hsub
    rw [h4_card] at hge
    rcases hdeg_i1 with ⟨h2, _⟩ | ⟨h4, _⟩
    · omega
    · exact h4
  have hfib_eq : ({R.α L₁[i₁], L₁[i₁ + 1], R.α L₂[i₂], L₂[i₂ + 1]} : Finset D) =
      Finset.univ.filter (fun z : D => R.src z = x) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | rfl | rfl | rfl
      · exact rfl
      · exact hsrc_i1
      · exact hsame
      · exact hsrc_i2
    · omega
  have hσ2_1 : R.σ (R.σ (R.α L₁[i₁])) = L₁[i₁ + 1] := by
    rcases hdeg_i1 with ⟨h2, _⟩ | ⟨_, h⟩
    · change (Finset.univ.filter (fun z : D => R.src z = x)).card = 2 at h2; omega
    · exact h.symm
  have hσ2_2 : R.σ (R.σ (R.α L₂[i₂])) = L₂[i₂ + 1] := by
    rcases hdeg_i2 with ⟨h2, _⟩ | ⟨_, h⟩
    · change (Finset.univ.filter (fun z : D => R.src z = x)).card = 2 at h2; omega
    · exact h.symm
  have hno_loop : ∀ z : D, R.src z = x → R.src (R.α z) ≠ x := by
    intro z hz hαz
    have hmem1 : z ∈ ({R.α L₁[i₁], L₁[i₁ + 1], R.α L₂[i₂], L₂[i₂ + 1]} : Finset D) := by rw [hfib_eq]; simp [hz]
    have hmem2 : R.α z ∈ ({R.α L₁[i₁], L₁[i₁ + 1], R.α L₂[i₂], L₂[i₂ + 1]} : Finset D) := by rw [hfib_eq]; simp [hαz]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with rfl | rfl | rfl | rfl
    · rw [R.α_invol] at hmem2
      rcases hmem2 with h | h | h | h
      · exact R.α_ne L₁[i₁] h.symm
      · exact (hL1_disj i₁ (i₁ + 1) (by omega) hi1 (by omega)).1 h
      · exact (hL12_disj i₁ (by omega) i₂ (by omega)).2 h
      · exact (hL12_disj i₁ (by omega) (i₂ + 1) hi2).1 h
    · rcases hmem2 with h | h | h | h
      · exact (hL1_disj (i₁ + 1) i₁ hi1 (by omega) (by omega)).1 (R.α.injective h)
      · exact R.α_ne L₁[i₁ + 1] h
      · exact (hL12_disj (i₁ + 1) hi1 i₂ (by omega)).1 (R.α.injective h)
      · exact (hL12_disj (i₁ + 1) hi1 (i₂ + 1) hi2).2 (by rw [← h, R.α_invol])
    · rw [R.α_invol] at hmem2
      rcases hmem2 with h | h | h | h
      · exact (hL12_disj i₁ (by omega) i₂ (by omega)).2 (by rw [← R.α_invol L₁[i₁], ← h])
      · exact (hL12_disj (i₁ + 1) hi1 i₂ (by omega)).1 h.symm
      · exact R.α_ne L₂[i₂] h.symm
      · exact (hL2_disj i₂ (i₂ + 1) (by omega) hi2 (by omega)).1 h
    · rcases hmem2 with h | h | h | h
      · exact (hL12_disj i₁ (by omega) (i₂ + 1) hi2).1 (R.α.injective h).symm
      · exact (hL12_disj (i₁ + 1) hi1 (i₂ + 1) hi2).2 h.symm
      · exact (hL2_disj (i₂ + 1) i₂ hi2 (by omega) (by omega)).1 (R.α.injective h)
      · exact R.α_ne L₂[i₂ + 1] h
  obtain ⟨R', hsrc', hα', hσ', hP'⟩ := rotSys_splice_deg4_pair_opposite R x
    (R.α L₁[i₁]) L₁[i₁ + 1] (R.α L₂[i₂]) L₂[i₂ + 1] hP hdeg4 rfl hsame hσ2_1 hσ2_2
    (fun h => (hL12_disj i₁ (by omega) i₂ (by omega)).1 (R.α.injective h).symm)
    (hL12_disj (i₁ + 1) hi1 i₂ (by omega)).2.symm hno_loop
  let W' := {w : W // w ≠ x}
  let D' := {z : D // R.src z ≠ x}
  have hD'_card : Fintype.card D' < k := by
    have h1 : Fintype.card D' + (Finset.univ.filter (fun z : D => R.src z = x)).card = Fintype.card D := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D)) (p := fun z => R.src z = x)
      have hsub : Fintype.card D' = (Finset.univ.filter (fun z : D => ¬ R.src z = x)).card :=
        Fintype.card_subtype _
      rw [Finset.card_univ] at this; omega
    omega
  let emb' : V → W' := fun v => ⟨emb v, fun h => hx_not ⟨v, h⟩⟩
  have hemb'_inj : Function.Injective emb' := fun v₁ v₂ h => hemb_inj (congrArg Subtype.val h)
  have hdeg_eq : ∀ w : W',
      (Finset.univ.filter (fun z : D' => R'.src z = w)).card =
      (Finset.univ.filter (fun z : D => R.src z = w.1)).card := by
    intro w
    refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact (hsrc' z).symm.trans (congrArg Subtype.val hz)
    · intro z₁ _ z₂ _ h; exact Subtype.ext h
    · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact ⟨⟨z, hz.symm ▸ w.2⟩, by simp [Subtype.ext_iff, hsrc', hz], rfl⟩
  -- Spliced dart identities: `(R'.α z).1 = R.α L₂[i₂+1]` when `z.1 = L₁[i₁]`, and `R.α L₁[i₁+1]` when `z.1 = L₂[i₂]`!
  have hα_sp1 : ∀ z : D', z.1 = L₁[i₁] → (R'.α z).1 = R.α L₂[i₂ + 1] := by
    intro z hz; rw [hα' z, hz, R.α_invol]; simp only [↓reduceIte]
  have hα_sp2 : ∀ z : D', z.1 = L₂[i₂] → (R'.α z).1 = R.α L₁[i₁ + 1] := by
    intro z hz; rw [hα' z, hz, R.α_invol, R.α_invol]
    have h1 : L₂[i₂] ≠ L₁[i₁] := (hL12_disj i₁ (by omega) i₂ (by omega)).1.symm
    have h2 : L₂[i₂] ≠ R.α L₂[i₂ + 1] := (hL2_disj i₂ (i₂ + 1) (by omega) hi2 (by omega)).2
    simp only [h1, h2, ↓reduceIte]
  -- Helper: `src ≠ x` and unchanged `α` for all remaining darts of `L₁, L₂`, and other trails!
  have hL1_src_ne : ∀ j (hj : j < L₁.length), j ≠ i₁ + 1 → R.src L₁[j] ≠ x := by
    intro j hj hne hsrcx
    have hmem : L₁[j] ∈ ({R.α L₁[i₁], L₁[i₁ + 1], R.α L₂[i₂], L₂[i₂ + 1]} : Finset D) := by rw [hfib_eq]; simp [hsrcx]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · by_cases hji : j = i₁
      · have h1 : L₁[j] = L₁[i₁] := by simp only [hji]
        exact R.α_ne L₁[i₁] (h1.symm.trans h).symm
      · exact (hL1_disj j i₁ hj (by omega) hji).2 h
    · exact (hL1_disj j (i₁ + 1) hj hi1 hne).1 h
    · exact (hL12_disj j hj i₂ (by omega)).2 h
    · exact (hL12_disj j hj (i₂ + 1) hi2).1 h
  have hL2_src_ne : ∀ j (hj : j < L₂.length), j ≠ i₂ + 1 → R.src L₂[j] ≠ x := by
    intro j hj hne hsrcx
    have hmem : L₂[j] ∈ ({R.α L₁[i₁], L₁[i₁ + 1], R.α L₂[i₂], L₂[i₂ + 1]} : Finset D) := by rw [hfib_eq]; simp [hsrcx]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact (hL12_disj i₁ (by omega) j hj).2 (by rw [← R.α_invol L₁[i₁], ← h])
    · exact (hL12_disj (i₁ + 1) hi1 j hj).1 h.symm
    · by_cases hji : j = i₂
      · have h1 : L₂[j] = L₂[i₂] := by simp only [hji]
        exact R.α_ne L₂[i₂] (h1.symm.trans h).symm
      · exact (hL2_disj j i₂ hj (by omega) hji).2 h
    · exact (hL2_disj j (i₂ + 1) hj hi2 hne).1 h
  have hother_src_ne : ∀ e (he : e ∈ E), e ≠ e₁ → e ≠ e₂ →
      ∀ j (hj : j < (trail e he).length), R.src (trail e he)[j] ≠ x := by
    intro e he hne1 hne2 j hj hsrcx
    have hmem : (trail e he)[j] ∈ ({R.α L₁[i₁], L₁[i₁ + 1], R.α L₂[i₂], L₂[i₂ + 1]} : Finset D) := by rw [hfib_eq]; simp [hsrcx]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · obtain ⟨p, hp, _⟩ := hL1_pair i₁ (by omega)
      exact hne1 (hdisj e he e₁ he1 ⟨j, hj⟩ p (by rw [h, R.α_invol, Sym2.eq_swap]; exact hp)).1
    · obtain ⟨p, hp, _⟩ := hL1_pair (i₁ + 1) hi1
      exact hne1 (hdisj e he e₁ he1 ⟨j, hj⟩ p (by rw [h]; exact hp)).1
    · obtain ⟨p, hp, _⟩ := hL2_pair i₂ (by omega)
      exact hne2 (hdisj e he e₂ he2 ⟨j, hj⟩ p (by rw [h, R.α_invol, Sym2.eq_swap]; exact hp)).1
    · obtain ⟨p, hp, _⟩ := hL2_pair (i₂ + 1) hi2
      exact hne2 (hdisj e he e₂ he2 ⟨j, hj⟩ p (by rw [h]; exact hp)).1
  have hα_plain : ∀ (z : D') (d : D), z.1 = d →
      d ≠ L₁[i₁] → d ≠ R.α L₂[i₂ + 1] → d ≠ L₂[i₂] → d ≠ R.α L₁[i₁ + 1] →
      (R'.α z).1 = R.α d := by
    intro z d hz h1 h2 h3 h4
    rw [hα' z, hz, R.α_invol, R.α_invol]; simp only [h1, h2, h3, h4, ↓reduceIte]
  -- Build new trails:
  -- `L₁_new := L₂.take (i₂ + 1) ++ L₁.drop (i₁ + 2)` (`u → v₁`, for `e₁`)!
  -- `L₂_new := L₁.take (i₁ + 1) ++ L₂.drop (i₂ + 2)` (`u → v₂`, for `e₂`)!
  let L₁_new : List D := L₂.take (i₂ + 1) ++ L₁.drop (i₁ + 2)
  let L₂_new : List D := L₁.take (i₁ + 1) ++ L₂.drop (i₂ + 2)
  have hL1_new_src : ∀ d ∈ L₁_new, R.src d ≠ x := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h1
      have hjlt : j < i₂ + 1 := by simp only [List.length_take] at hj; omega
      rw [List.getElem_take]; exact hL2_src_ne j (by omega) (by omega)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
      have hjlt : i₁ + 2 + j < L₁.length := by simp only [List.length_drop] at hj; omega
      rw [List.getElem_drop]; exact hL1_src_ne (i₁ + 2 + j) hjlt (by omega)
  have hL2_new_src : ∀ d ∈ L₂_new, R.src d ≠ x := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h1
      have hjlt : j < i₁ + 1 := by simp only [List.length_take] at hj; omega
      rw [List.getElem_take]; exact hL1_src_ne j (by omega) (by omega)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
      have hjlt : i₂ + 2 + j < L₂.length := by simp only [List.length_drop] at hj; omega
      rw [List.getElem_drop]; exact hL2_src_ne (i₂ + 2 + j) hjlt (by omega)
  let liftList : ∀ (M : List D), (∀ d ∈ M, R.src d ≠ x) → List D' :=
    fun M hM => M.pmap (fun d hd => ⟨d, hd⟩) hM
  let trail' : ∀ e ∈ E, List D' := fun e he =>
    if h1 : e = e₁ then liftList L₁_new hL1_new_src
    else if h2 : e = e₂ then liftList L₂_new hL2_new_src
    else liftList (trail e he) (fun d hd => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
      exact hother_src_ne e he h1 h2 j hj)
  -- Reusable proof that spliced list `A.take (ia + 1) ++ B.drop (ib + 2)` is `IsStraightTrail`!
  have hrep' : IsCrossingRep E R' emb' trail' := by
    refine ⟨hP', hemb'_inj, ?_, ?_⟩
    · intro e he
      by_cases he_1 : e = e₁
      · cases he_1
        refine ⟨u, v₁, he1_eq, ?_⟩
        simp only [trail', eq_self, ↓reduceDIte, L₁_new]
        exact spliced_trail_isStraight R x R' emb emb' (fun _ => rfl) hsrc' hσ' hdeg_eq u v₁ L₂ L₁ i₂ i₁ hi2 hi1 hL1_new_src
          hst2.2.1 hst1.2.2.1 hst2.2.2.2 hst1.2.2.2
          (fun z j hj hz => hα_plain z L₂[j] hz
            (hL12_disj i₁ (by omega) j (by omega)).1.symm
            (hL2_disj j (i₂ + 1) (by omega) hi2 (by omega)).2
            (hL2_disj j i₂ (by omega) (by omega) (by omega)).1
            (fun h => (hL12_disj (i₁ + 1) hi1 j (by omega)).2 (by rw [← R.α_invol L₁[i₁ + 1], ← h])))
          hα_sp2
          (fun z j hj hjlt hz => hα_plain z L₁[j] hz
            (hL1_disj j i₁ hjlt (by omega) (by omega)).1
            (hL12_disj j hjlt (i₂ + 1) hi2).2
            (hL12_disj j hjlt i₂ (by omega)).1
            (hL1_disj j (i₁ + 1) hjlt hi1 (by omega)).2)
      · by_cases he_2 : e = e₂
        · cases he_2
          refine ⟨u, v₂, he2_eq, ?_⟩
          simp only [trail', he_1, eq_self, ↓reduceDIte, L₂_new]
          exact spliced_trail_isStraight R x R' emb emb' (fun _ => rfl) hsrc' hσ' hdeg_eq u v₂ L₁ L₂ i₁ i₂ hi1 hi2 hL2_new_src
            hst1.2.1 hst2.2.2.1 hst1.2.2.2 hst2.2.2.2
            (fun z j hj hz => hα_plain z L₁[j] hz
              (hL1_disj j i₁ (by omega) (by omega) (by omega)).1
              (hL12_disj j (by omega) (i₂ + 1) hi2).2
              (hL12_disj j (by omega) i₂ (by omega)).1
              (hL1_disj j (i₁ + 1) (by omega) hi1 (by omega)).2)
            hα_sp1
            (fun z j hj hjlt hz => hα_plain z L₂[j] hz
              (hL12_disj i₁ (by omega) j hjlt).1.symm
              (hL2_disj j (i₂ + 1) hjlt hi2 (by omega)).2
              (hL2_disj j i₂ hjlt (by omega) (by omega)).1
              (fun h => (hL12_disj (i₁ + 1) hi1 j hjlt).2 (by rw [← R.α_invol L₁[i₁ + 1], ← h])))
        · -- `e ≠ e₁, e ≠ e₂`: unchanged!
          rcases htrails e he with ⟨a, b, he_eq, hne_e, hhead_e, hlast_e, hstep_e⟩
          refine ⟨a, b, he_eq, ?_⟩
          have hsrc_e : ∀ d ∈ trail e he, R.src d ≠ x := fun d hd => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd; exact hother_src_ne e he he_1 he_2 j hj
          simp only [trail', he_1, he_2, ↓reduceDIte]
          have hne_p : liftList (trail e he) hsrc_e ≠ [] := by simp [liftList, hne_e]
          have hα_o : ∀ (z : D') (j : ℕ) (hj : j < (trail e he).length), z.1 = (trail e he)[j] →
              (R'.α z).1 = R.α (trail e he)[j] := by
            intro z j hj hz
            apply hα_plain z _ hz
            · intro h; obtain ⟨p, hp, _⟩ := hL1_pair i₁ (by omega)
              exact he_1 (hdisj e he e₁ he1 ⟨j, hj⟩ p (by rw [h]; exact hp)).1
            · intro h; obtain ⟨p, hp, _⟩ := hL2_pair (i₂ + 1) hi2
              exact he_2 (hdisj e he e₂ he2 ⟨j, hj⟩ p (by rw [h, R.α_invol, Sym2.eq_swap]; exact hp)).1
            · intro h; obtain ⟨p, hp, _⟩ := hL2_pair i₂ (by omega)
              exact he_2 (hdisj e he e₂ he2 ⟨j, hj⟩ p (by rw [h]; exact hp)).1
            · intro h; obtain ⟨p, hp, _⟩ := hL1_pair (i₁ + 1) hi1
              exact he_1 (hdisj e he e₁ he1 ⟨j, hj⟩ p (by rw [h, R.α_invol, Sym2.eq_swap]; exact hp)).1
          refine ⟨hne_p, ?_, ?_, ?_⟩
          · apply Subtype.ext; rw [hsrc', List.head_eq_getElem_zero]
            simp only [liftList, List.getElem_pmap]
            rw [← List.head_eq_getElem_zero hne_e]; exact hhead_e
          · apply Subtype.ext; rw [hsrc', List.getLast_eq_getElem hne_p]
            have hv : ((liftList (trail e he) hsrc_e)[(liftList (trail e he) hsrc_e).length - 1]'(by
              have := List.length_pos_of_ne_nil hne_p; omega)).1 =
                (trail e he)[(trail e he).length - 1]'(by have := List.length_pos_of_ne_nil hne_e; omega) := by
              simp only [liftList, List.getElem_pmap, List.length_pmap]
            rw [hα_o _ ((trail e he).length - 1) (by have := List.length_pos_of_ne_nil hne_e; omega) hv,
              ← List.getLast_eq_getElem hne_e]
            exact hlast_e
          · intro j hj
            have hj' : j + 1 < (trail e he).length := by simp [liftList] at hj; exact hj
            obtain ⟨hnot_j, hsrc_j, hdeg_j⟩ := hstep_e j hj'
            have hα_val : (R'.α (liftList (trail e he) hsrc_e)[j]).1 = R.α (trail e he)[j] :=
              hα_o _ j (by omega) (by simp only [liftList, List.getElem_pmap])
            have hw_val : (R'.src (R'.α (liftList (trail e he) hsrc_e)[j])).1 = R.src (R.α (trail e he)[j]) := by
              rw [hsrc', hα_val]
            refine ⟨fun ⟨v, hv⟩ => hnot_j ⟨v, (congrArg Subtype.val hv).trans hw_val⟩,
              Subtype.ext (by rw [hsrc', hw_val]; simp only [liftList, List.getElem_pmap]; exact hsrc_j), ?_⟩
            rw [hdeg_eq, hw_val]
            rcases hdeg_j with ⟨h2, hσ⟩ | ⟨h4, hσ2⟩
            · left; exact ⟨h2, Subtype.ext (by rw [hσ', hα_val]; simp only [liftList, List.getElem_pmap]; exact hσ)⟩
            · right; exact ⟨h4, Subtype.ext (by rw [hσ', hσ', hα_val]; simp only [liftList, List.getElem_pmap]; exact hσ2)⟩
    · -- Dart-pair disjointness in `R'`!
      -- Classify each `(e, j)` into 4 disjoint classes of dart-pairs:
      --   (C1) `e = e₁, j = i₂` → `{L₂[i₂], R.α L₁[i₁+1]}`
      --   (C2) `e = e₂, j = i₁` → `{L₁[i₁], R.α L₂[i₂+1]}`
      --   (C3) plain dart of `L₁` (`idx ∉ {i₁, i₁+1}`) or `L₂` (`idx ∉ {i₂, i₂+1}`)
      --   (C4) plain dart of `trail e` (`e ∉ {e₁, e₂}`)
      intro ea ha eb hb ja jb heq
      have hval : s(((trail' ea ha)[ja.1]).1, (R'.α (trail' ea ha)[ja.1]).1) =
          s(((trail' eb hb)[jb.1]).1, (R'.α (trail' eb hb)[jb.1]).1) := by
        exact sym2_val_eq_of_eq heq
      -- Map each `(e, j)` to its unique tag in `(e_orig, idx_orig)` of the FIRST dart `d.1`!
      -- Notice: for EVERY `(e, j)`, `d.1` AND `(R'.α d).1` uniquely determine `(e, j)`!
      have htag : ∀ e (he : e ∈ E) (j : Fin (trail' e he).length),
          ∃ (e_d : Sym2 V) (he_d : e_d ∈ E) (idx_d : Fin (trail e_d he_d).length),
            s(((trail' e he)[j.1]).1, R.α ((trail' e he)[j.1]).1) =
              s((trail e_d he_d)[idx_d.1], R.α (trail e_d he_d)[idx_d.1]) ∧
            (e = e₁ → j.1 ≤ i₂ → e_d = e₂ ∧ ∃ k : ℕ, k ≤ i₂ ∧ ∃ hk : k < L₂.length, ((trail' e he)[j.1]).1 = L₂[k] ∧ k = j.1) ∧
            (e = e₁ → ¬ j.1 ≤ i₂ → e_d = e₁ ∧ ∃ k : ℕ, i₁ + 2 ≤ k ∧ ∃ hk : k < L₁.length, ((trail' e he)[j.1]).1 = L₁[k] ∧ k = i₁ + 1 + (j.1 - i₂)) ∧
            (e = e₂ → j.1 ≤ i₁ → e_d = e₁ ∧ ∃ k : ℕ, k ≤ i₁ ∧ ∃ hk : k < L₁.length, ((trail' e he)[j.1]).1 = L₁[k] ∧ k = j.1) ∧
            (e = e₂ → ¬ j.1 ≤ i₁ → e_d = e₂ ∧ ∃ k : ℕ, i₂ + 2 ≤ k ∧ ∃ hk : k < L₂.length, ((trail' e he)[j.1]).1 = L₂[k] ∧ k = i₂ + 1 + (j.1 - i₁)) ∧
            (e ≠ e₁ → e ≠ e₂ → e_d = e ∧ idx_d.1 = j.1) := by
        intro e he j
        by_cases h1 : e = e₁
        · cases h1
          have hjlt : j.1 < (i₂ + 1) + (L₁.length - (i₁ + 2)) := by
            have := j.2; simp only [trail', eq_self, ↓reduceDIte, liftList, List.length_pmap, L₁_new,
              List.length_append, List.length_take, List.length_drop] at this; omega
          have hlen_tk2 : (L₂.take (i₂ + 1)).length = i₂ + 1 := List.length_take_of_le (by omega)
          by_cases hle : j.1 ≤ i₂
          · have hv : ((trail' e₁ he)[j.1]).1 = L₂[j.1]'(by omega) := by
              simp only [trail', eq_self, ↓reduceDIte, liftList, List.getElem_pmap, L₁_new]
              rw [List.getElem_append_left (by rw [hlen_tk2]; omega), List.getElem_take]
            obtain ⟨p, hp, _⟩ := hL2_pair j.1 (by omega)
            exact ⟨e₂, he2, p, by rw [hv]; exact hp, fun _ _ => ⟨rfl, j.1, hle, by omega, hv, rfl⟩,
              fun _ h => (h hle).elim, fun h => (hne12_e h).elim, fun h => (hne12_e h).elim, fun h => (h rfl).elim⟩
          · set k := i₁ + 1 + (j.1 - i₂)
            have hklt : k < L₁.length := by dsimp [k]; omega
            have hv : ((trail' e₁ he)[j.1]).1 = L₁[k] := by
              simp only [trail', eq_self, ↓reduceDIte, liftList, List.getElem_pmap, L₁_new]
              rw [List.getElem_append_right (by rw [hlen_tk2]; omega), List.getElem_drop]
              have hidx : i₁ + 2 + (j.1 - (L₂.take (i₂ + 1)).length) = k := by rw [hlen_tk2]; dsimp [k]; omega
              simp only [hidx]
            obtain ⟨p, hp, _⟩ := hL1_pair k hklt
            exact ⟨e₁, he1, p, by rw [hv]; exact hp, fun _ h => (hle h).elim,
              fun _ _ => ⟨rfl, k, by dsimp [k]; omega, hklt, hv, rfl⟩,
              fun h => (hne12_e h).elim, fun h => (hne12_e h).elim, fun h => (h rfl).elim⟩
        · by_cases h2 : e = e₂
          · cases h2
            have hjlt : j.1 < (i₁ + 1) + (L₂.length - (i₂ + 2)) := by
              have := j.2; simp only [trail', h1, eq_self, ↓reduceDIte, liftList, List.length_pmap, L₂_new,
                List.length_append, List.length_take, List.length_drop] at this; omega
            have hlen_tk1 : (L₁.take (i₁ + 1)).length = i₁ + 1 := List.length_take_of_le (by omega)
            by_cases hle : j.1 ≤ i₁
            · have hv : ((trail' e₂ he)[j.1]).1 = L₁[j.1]'(by omega) := by
                simp only [trail', h1, eq_self, ↓reduceDIte, liftList, List.getElem_pmap, L₂_new]
                rw [List.getElem_append_left (by rw [hlen_tk1]; omega), List.getElem_take]
              obtain ⟨p, hp, _⟩ := hL1_pair j.1 (by omega)
              exact ⟨e₁, he1, p, by rw [hv]; exact hp, fun h => (h1 h).elim, fun h => (h1 h).elim,
                fun _ _ => ⟨rfl, j.1, hle, by omega, hv, rfl⟩, fun _ h => (h hle).elim, fun _ h => (h rfl).elim⟩
            · set k := i₂ + 1 + (j.1 - i₁)
              have hklt : k < L₂.length := by dsimp [k]; omega
              have hv : ((trail' e₂ he)[j.1]).1 = L₂[k] := by
                simp only [trail', h1, eq_self, ↓reduceDIte, liftList, List.getElem_pmap, L₂_new]
                rw [List.getElem_append_right (by rw [hlen_tk1]; omega), List.getElem_drop]
                have hidx : i₂ + 2 + (j.1 - (L₁.take (i₁ + 1)).length) = k := by rw [hlen_tk1]; dsimp [k]; omega
                simp only [hidx]
              obtain ⟨p, hp, _⟩ := hL2_pair k hklt
              exact ⟨e₂, he2, p, by rw [hv]; exact hp, fun h => (h1 h).elim, fun h => (h1 h).elim,
                fun _ h => (hle h).elim, fun _ _ => ⟨rfl, k, by dsimp [k]; omega, hklt, hv, rfl⟩, fun _ h => (h rfl).elim⟩
          · have hjlt : j.1 < (trail e he).length := by
              have := j.2; simp only [trail', h1, h2, ↓reduceDIte, liftList, List.length_pmap] at this; exact this
            have hv : ((trail' e he)[j.1]).1 = (trail e he)[j.1] := by simp [trail', h1, h2, ↓reduceDIte, liftList]
            exact ⟨e, he, ⟨j.1, hjlt⟩, by rw [hv], fun h => (h1 h).elim, fun h => (h1 h).elim,
              fun h => (h2 h).elim, fun h => (h2 h).elim, fun _ _ => ⟨rfl, rfl⟩⟩
      -- Notice: no dart `d.1` in `trail'` is in `{L₁[i₁+1], R.α L₁[i₁+1], L₂[i₂+1], R.α L₂[i₂+1]}`!
      have hnot_dropped : ∀ e (he : e ∈ E) (j : Fin (trail' e he).length),
          ((trail' e he)[j.1]).1 ≠ R.α L₁[i₁ + 1] ∧ ((trail' e he)[j.1]).1 ≠ R.α L₂[i₂ + 1] := by
        intro e he j
        obtain ⟨ed, hed, idxd, hpair_d, ha1, ha2, hb1, hb2, ho⟩ := htag e he j
        by_cases h1 : e = e₁
        · by_cases hle : j.1 ≤ i₂
          · obtain ⟨_, k, hkle, hklt, hv, _⟩ := ha1 h1 hle
            rw [hv]; exact ⟨fun h => (hL12_disj (i₁ + 1) hi1 k hklt).2 (by rw [h, R.α_invol]),
              (hL2_disj k (i₂ + 1) hklt hi2 (by omega)).2⟩
          · obtain ⟨_, k, hkle, hklt, hv, _⟩ := ha2 h1 hle
            rw [hv]; exact ⟨(hL1_disj k (i₁ + 1) hklt hi1 (by omega)).2,
              (hL12_disj k hklt (i₂ + 1) hi2).2⟩
        · by_cases h2 : e = e₂
          · by_cases hle : j.1 ≤ i₁
            · obtain ⟨_, k, hkle, hklt, hv, _⟩ := hb1 h2 hle
              rw [hv]; exact ⟨(hL1_disj k (i₁ + 1) hklt hi1 (by omega)).2,
                (hL12_disj k hklt (i₂ + 1) hi2).2⟩
            · obtain ⟨_, k, hkle, hklt, hv, _⟩ := hb2 h2 hle
              rw [hv]; exact ⟨fun h => (hL12_disj (i₁ + 1) hi1 k hklt).2 (by rw [h, R.α_invol]),
                (hL2_disj k (i₂ + 1) hklt hi2 (by omega)).2⟩
          · obtain ⟨hed_eq, _⟩ := ho h1 h2
            constructor
            · intro h; obtain ⟨p, hp, _⟩ := hL1_pair (i₁ + 1) hi1
              exact h1 (hed_eq.symm.trans (hdisj ed hed e₁ he1 idxd p (hpair_d.symm.trans (by rw [h, R.α_invol, Sym2.eq_swap]; exact hp))).1)
            · intro h; obtain ⟨p, hp, _⟩ := hL2_pair (i₂ + 1) hi2
              exact h2 (hed_eq.symm.trans (hdisj ed hed e₂ he2 idxd p (hpair_d.symm.trans (by rw [h, R.α_invol, Sym2.eq_swap]; exact hp))).1)
      -- Furthermore, `(R'.α d).1` is ALWAYS either `R.α d.1`, or `R.α L₁[i₁+1]`, or `R.α L₂[i₂+1]`!
      have hα_case : ∀ e (he : e ∈ E) (j : Fin (trail' e he).length),
          (R'.α (trail' e he)[j.1]).1 = R.α ((trail' e he)[j.1]).1 ∨
          (R'.α (trail' e he)[j.1]).1 = R.α L₁[i₁ + 1] ∨
          (R'.α (trail' e he)[j.1]).1 = R.α L₂[i₂ + 1] := by
        intro e he j
        by_cases c1 : ((trail' e he)[j.1]).1 = L₁[i₁]
        · right; right; rw [hα' (trail' e he)[j.1], R.α_invol, R.α_invol]; simp only [c1, ↓reduceIte]
        · have c2 : ((trail' e he)[j.1]).1 ≠ R.α L₂[i₂ + 1] := (hnot_dropped e he j).2
          by_cases c3 : ((trail' e he)[j.1]).1 = L₂[i₂]
          · right; left; rw [hα' (trail' e he)[j.1], R.α_invol, R.α_invol]
            simp only [c1, ↓reduceIte]; simp only [c2, ↓reduceIte]; simp only [c3, ↓reduceIte]
          · have c4 : ((trail' e he)[j.1]).1 ≠ R.α L₁[i₁ + 1] := (hnot_dropped e he j).1
            left; rw [hα' (trail' e he)[j.1], R.α_invol, R.α_invol]
            simp only [c1, ↓reduceIte]; simp only [c2, ↓reduceIte]; simp only [c3, ↓reduceIte]; simp only [c4, ↓reduceIte]
      -- Hence from `hval : s(da, α' da) = s(db, α' db)`, we MUST have `s(da, α da) = s(db, α db)`!
      have hsame_orig : s(((trail' ea ha)[ja.1]).1, R.α ((trail' ea ha)[ja.1]).1) =
          s(((trail' eb hb)[jb.1]).1, R.α ((trail' eb hb)[jb.1]).1) := by
        rw [Sym2.eq_iff] at hval
        rcases hval with ⟨hd, _⟩ | ⟨h1, _⟩
        · rw [hd]
        · rcases hα_case eb hb jb with hαb | hαb | hαb
          · rw [hαb] at h1; rw [h1, R.α_invol, Sym2.eq_swap]
          · exact absurd (h1.trans hαb) (hnot_dropped ea ha ja).1
          · exact absurd (h1.trans hαb) (hnot_dropped ea ha ja).2
      obtain ⟨eda, heda, idxa, hpa, ha1, ha2, hb1, hb2, hoa⟩ := htag ea ha ja
      obtain ⟨edb, hedb, idxb, hpb, ha1', ha2', hb1', hb2', hob⟩ := htag eb hb jb
      have ⟨he_eq, hidx_eq⟩ := hdisj eda heda edb hedb idxa idxb (hpa.symm.trans (hsame_orig.trans hpb))
      -- Deduce `ea = eb ∧ ja.1 = jb.1` from `eda = edb ∧ idxa.1 = idxb.1` and `hsame_orig`!
      have hda_eq_db : s(((trail' ea ha)[ja.1]).1, R.α ((trail' ea ha)[ja.1]).1) =
          s(((trail' eb hb)[jb.1]).1, R.α ((trail' eb hb)[jb.1]).1) := hsame_orig
      by_cases ha_1 : ea = e₁
      · by_cases hb_1 : eb = e₁
        · refine ⟨ha_1.trans hb_1.symm, ?_⟩
          by_cases hlea : ja.1 ≤ i₂ <;> by_cases hleb : jb.1 ≤ i₂
          · obtain ⟨_, ka, _, hka, hva, hka_eq⟩ := ha1 ha_1 hlea
            obtain ⟨_, kb, _, hkb, hvb, hkb_eq⟩ := ha1' hb_1 hleb
            rw [hva, hvb] at hda_eq_db
            have hk_eq : ka = kb := by
              by_contra hne; exact (hL2_pair ka hka).choose_spec.2 kb hkb hne hda_eq_db
            omega
          · obtain ⟨he_a, _⟩ := ha1 ha_1 hlea; obtain ⟨he_b, _⟩ := ha2' hb_1 hleb
            exact absurd (he_a.symm.trans (he_eq.trans he_b)) hne12_e.symm
          · obtain ⟨he_a, _⟩ := ha2 ha_1 hlea; obtain ⟨he_b, _⟩ := ha1' hb_1 hleb
            exact absurd (he_a.symm.trans (he_eq.trans he_b)) hne12_e
          · obtain ⟨_, ka, _, hka, hva, hka_eq⟩ := ha2 ha_1 hlea
            obtain ⟨_, kb, _, hkb, hvb, hkb_eq⟩ := ha2' hb_1 hleb
            rw [hva, hvb] at hda_eq_db
            have hk_eq : ka = kb := by
              by_contra hne; exact (hL1_pair ka hka).choose_spec.2 kb hkb hne hda_eq_db
            omega
        · by_cases hb_2 : eb = e₂
          · exfalso
            by_cases hlea : ja.1 ≤ i₂ <;> by_cases hleb : jb.1 ≤ i₁
            · obtain ⟨he_a, _⟩ := ha1 ha_1 hlea; obtain ⟨he_b, _⟩ := hb1' hb_2 hleb
              exact hne12_e.symm (he_a.symm.trans (he_eq.trans he_b))
            · obtain ⟨_, ka, hklea, hka, hva, _⟩ := ha1 ha_1 hlea
              obtain ⟨_, kb, hkleb, hkb, hvb, _⟩ := hb2' hb_2 hleb
              rw [hva, hvb] at hda_eq_db
              exact (hL2_pair ka hka).choose_spec.2 kb hkb (by omega) hda_eq_db
            · obtain ⟨_, ka, hklea, hka, hva, _⟩ := ha2 ha_1 hlea
              obtain ⟨_, kb, hkleb, hkb, hvb, _⟩ := hb1' hb_2 hleb
              rw [hva, hvb] at hda_eq_db
              exact (hL1_pair ka hka).choose_spec.2 kb hkb (by omega) hda_eq_db
            · obtain ⟨he_a, _⟩ := ha2 ha_1 hlea; obtain ⟨he_b, _⟩ := hb2' hb_2 hleb
              exact hne12_e (he_a.symm.trans (he_eq.trans he_b))
          · exfalso
            obtain ⟨he_b, _⟩ := hob hb_1 hb_2
            by_cases hlea : ja.1 ≤ i₂
            · obtain ⟨he_a, _⟩ := ha1 ha_1 hlea; exact hb_2 (he_b.symm.trans (he_eq.symm.trans he_a))
            · obtain ⟨he_a, _⟩ := ha2 ha_1 hlea; exact hb_1 (he_b.symm.trans (he_eq.symm.trans he_a))
      · by_cases ha_2 : ea = e₂
        · by_cases hb_1 : eb = e₁
          · exfalso
            by_cases hlea : ja.1 ≤ i₁ <;> by_cases hleb : jb.1 ≤ i₂
            · obtain ⟨he_a, _⟩ := hb1 ha_2 hlea; obtain ⟨he_b, _⟩ := ha1' hb_1 hleb
              exact hne12_e (he_a.symm.trans (he_eq.trans he_b))
            · obtain ⟨_, ka, hklea, hka, hva, _⟩ := hb1 ha_2 hlea
              obtain ⟨_, kb, hkleb, hkb, hvb, _⟩ := ha2' hb_1 hleb
              rw [hva, hvb] at hda_eq_db
              exact (hL1_pair ka hka).choose_spec.2 kb hkb (by omega) hda_eq_db
            · obtain ⟨_, ka, hklea, hka, hva, _⟩ := hb2 ha_2 hlea
              obtain ⟨_, kb, hkleb, hkb, hvb, _⟩ := ha1' hb_1 hleb
              rw [hva, hvb] at hda_eq_db
              exact (hL2_pair ka hka).choose_spec.2 kb hkb (by omega) hda_eq_db
            · obtain ⟨he_a, _⟩ := hb2 ha_2 hlea; obtain ⟨he_b, _⟩ := ha2' hb_1 hleb
              exact hne12_e.symm (he_a.symm.trans (he_eq.trans he_b))
          · by_cases hb_2 : eb = e₂
            · refine ⟨ha_2.trans hb_2.symm, ?_⟩
              by_cases hlea : ja.1 ≤ i₁ <;> by_cases hleb : jb.1 ≤ i₁
              · obtain ⟨_, ka, _, hka, hva, hka_eq⟩ := hb1 ha_2 hlea
                obtain ⟨_, kb, _, hkb, hvb, hkb_eq⟩ := hb1' hb_2 hleb
                rw [hva, hvb] at hda_eq_db
                have hk_eq : ka = kb := by
                  by_contra hne; exact (hL1_pair ka hka).choose_spec.2 kb hkb hne hda_eq_db
                omega
              · obtain ⟨he_a, _⟩ := hb1 ha_2 hlea; obtain ⟨he_b, _⟩ := hb2' hb_2 hleb
                exact absurd (he_a.symm.trans (he_eq.trans he_b)) hne12_e
              · obtain ⟨he_a, _⟩ := hb2 ha_2 hlea; obtain ⟨he_b, _⟩ := hb1' hb_2 hleb
                exact absurd (he_a.symm.trans (he_eq.trans he_b)) hne12_e.symm
              · obtain ⟨_, ka, _, hka, hva, hka_eq⟩ := hb2 ha_2 hlea
                obtain ⟨_, kb, _, hkb, hvb, hkb_eq⟩ := hb2' hb_2 hleb
                rw [hva, hvb] at hda_eq_db
                have hk_eq : ka = kb := by
                  by_contra hne; exact (hL2_pair ka hka).choose_spec.2 kb hkb hne hda_eq_db
                omega
            · exfalso
              obtain ⟨he_b, _⟩ := hob hb_1 hb_2
              by_cases hlea : ja.1 ≤ i₁
              · obtain ⟨he_a, _⟩ := hb1 ha_2 hlea; exact hb_1 (he_b.symm.trans (he_eq.symm.trans he_a))
              · obtain ⟨he_a, _⟩ := hb2 ha_2 hlea; exact hb_2 (he_b.symm.trans (he_eq.symm.trans he_a))
        · obtain ⟨he_a, hja_eq⟩ := hoa ha_1 ha_2
          by_cases hb_1 : eb = e₁
          · exfalso
            by_cases hleb : jb.1 ≤ i₂
            · obtain ⟨he_b, _⟩ := ha1' hb_1 hleb; exact ha_2 (he_a.symm.trans (he_eq.trans he_b))
            · obtain ⟨he_b, _⟩ := ha2' hb_1 hleb; exact ha_1 (he_a.symm.trans (he_eq.trans he_b))
          · by_cases hb_2 : eb = e₂
            · exfalso
              by_cases hleb : jb.1 ≤ i₁
              · obtain ⟨he_b, _⟩ := hb1' hb_2 hleb; exact ha_1 (he_a.symm.trans (he_eq.trans he_b))
              · obtain ⟨he_b, _⟩ := hb2' hb_2 hleb; exact ha_2 (he_a.symm.trans (he_eq.trans he_b))
            · obtain ⟨he_b, hjb_eq⟩ := hob hb_1 hb_2
              exact ⟨he_a.symm.trans (he_eq.trans he_b), hja_eq.symm.trans (hidx_eq.trans hjb_eq)⟩
  have hdeg4_le : (deg4NonReal R' emb').card ≤ (deg4NonReal R emb).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro w hw
    simp only [Finset.mem_coe, deg4NonReal, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, not_exists] at hw ⊢
    refine ⟨fun v hv => hw.1 v (Subtype.ext hv), (hdeg_eq w).symm.trans hw.2⟩
  exact ⟨_, _, _, _, _, _, R', emb', trail', hD'_card, hrep', hdeg4_le⟩

open Classical in
/-- Uncrossing induction: any planar crossing representation (R, emb, trail) of a simple graph G
can be uncrossed into one with at most as many degree-4 non-real vertices, where NO trail has a
self-crossing and EVERY pair of distinct trails sharing an internal vertex corresponds to
**vertex-disjoint** edges of G! -/
theorem uncross_to_independent_crossings {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) :
    ∀ (k : ℕ) {W D : Type} [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
      (R : RotSys W D) (emb : V → W) (trail : ∀ e ∈ E, List D),
      Fintype.card D = k →
      IsCrossingRep E R emb trail →
      ∃ (W' D' : Type) (_ : Fintype W') (_ : Fintype D') (_ : DecidableEq W') (_ : DecidableEq D')
        (R' : RotSys W' D') (emb' : V → W') (trail' : ∀ e ∈ E, List D'),
        IsCrossingRep E R' emb' trail' ∧
        (deg4NonReal R' emb').card ≤ (deg4NonReal R emb).card ∧
        (∀ e (he : e ∈ E) (i₁ i₂ : ℕ) (h1 : i₁ + 1 < (trail' e he).length)
          (h2 : i₂ + 1 < (trail' e he).length),
          R'.src (R'.α (trail' e he)[i₁]) = R'.src (R'.α (trail' e he)[i₂]) → i₁ = i₂) ∧
        (∀ e₁ (h1 : e₁ ∈ E) e₂ (h2 : e₂ ∈ E), e₁ ≠ e₂ →
          ∀ (i₁ i₂ : ℕ) (hi1 : i₁ + 1 < (trail' e₁ h1).length) (hi2 : i₂ + 1 < (trail' e₂ h2).length),
          R'.src (R'.α (trail' e₁ h1)[i₁]) = R'.src (R'.α (trail' e₂ h2)[i₂]) →
          ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W D _ _ _ _ R emb trail hDk hrep
    by_cases hself : ∃ e, ∃ he : e ∈ E, ∃ (i₁ i₂ : ℕ),
        ∃ (h1 : i₁ + 1 < (trail e he).length) (h2 : i₂ + 1 < (trail e he).length),
        i₁ < i₂ ∧ R.src (R.α (trail e he)[i₁]) = R.src (R.α (trail e he)[i₂])
    · obtain ⟨W', D', _, _, _, _, R', emb', trail', hlt, hrep', hdeg4⟩ :=
        uncross_step_self E R emb trail hrep hself
      obtain ⟨W'', D'', _, _, _, _, R'', emb'', trail'', hrep'', hcard'', hnoself'', hdisj''⟩ :=
        ih _ (hDk ▸ hlt) R' emb' trail' rfl hrep'
      exact ⟨W'', D'', _, _, _, _, R'', emb'', trail'', hrep'', hcard''.trans hdeg4, hnoself'', hdisj''⟩
    · push Not at hself
      have hnoself : ∀ e (he : e ∈ E) (i₁ i₂ : ℕ) (h1 : i₁ + 1 < (trail e he).length)
          (h2 : i₂ + 1 < (trail e he).length),
          R.src (R.α (trail e he)[i₁]) = R.src (R.α (trail e he)[i₂]) → i₁ = i₂ := by
        intro e he i₁ i₂ h1 h2 heq
        rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · exact absurd heq (hself e he i₁ i₂ h1 h2 hlt)
        · rfl
        · exact absurd heq.symm (hself e he i₂ i₁ h2 h1 hgt)
      by_cases hadj : ∃ e₁, ∃ h1 : e₁ ∈ E, ∃ e₂, ∃ h2 : e₂ ∈ E, e₁ ≠ e₂ ∧
          ∃ (i₁ i₂ : ℕ), ∃ (hi1 : i₁ + 1 < (trail e₁ h1).length) (hi2 : i₂ + 1 < (trail e₂ h2).length),
          R.src (R.α (trail e₁ h1)[i₁]) = R.src (R.α (trail e₂ h2)[i₂]) ∧
          ∃ u : V, u ∈ e₁ ∧ u ∈ e₂
      · obtain ⟨W', D', _, _, _, _, R', emb', trail', hlt, hrep', hdeg4⟩ :=
          uncross_step_adj E R emb trail hrep hnoself hadj
        obtain ⟨W'', D'', _, _, _, _, R'', emb'', trail'', hrep'', hcard'', hnoself'', hdisj''⟩ :=
          ih _ (hDk ▸ hlt) R' emb' trail' rfl hrep'
        exact ⟨W'', D'', _, _, _, _, R'', emb'', trail'', hrep'', hcard''.trans hdeg4, hnoself'', hdisj''⟩
      · push Not at hadj
        exact ⟨W, D, _, _, _, _, R, emb, trail, hrep, le_rfl,
          hnoself, fun e₁ h1 e₂ h2 hne i₁ i₂ hi1 hi2 hsame v ⟨hv1, hv2⟩ =>
            hadj e₁ h1 e₂ h2 hne i₁ i₂ hi1 hi2 hsame v hv1 hv2⟩

set_option maxHeartbeats 600000 in
/-- **Planar Subgraph Edge Bound for Crossing-Free Trails:**
Given a planar rotation system `R` with an injective vertex embedding `emb : S → W` and
a set of simple edges `E_keep` on `S` represented by pairwise internally-vertex-disjoint,
self-intersection-free, dart-pair-disjoint trails in `R`, we have `E_keep.card ≤ 3 * S.card`! -/
lemma crossingFree_trails_edge_le {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (E_keep : Finset (Sym2 V))
    (hE_sub : ∀ e ∈ E_keep, ∃ u v : V, u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ e = s(u, v)) :
    ∀ (m : ℕ) {W D : Type*} [Fintype W] [Fintype D] [DecidableEq W] [DecidableEq D]
      (R : RotSys W D) (emb : S → W) (trail : ∀ e ∈ E_keep, List D),
      Fintype.card W + Fintype.card D = m →
      R.IsPlanar →
      Function.Injective emb →
      (∀ e (he : e ∈ E_keep), ∃ u v : S, e = s(u.1, v.1) ∧
        ∃ hne : (trail e he) ≠ [],
        R.src ((trail e he).head hne) = emb u ∧
        R.src (R.α ((trail e he).getLast hne)) = emb v ∧
        ∀ i (hi : i + 1 < (trail e he).length),
          R.src (R.α (trail e he)[i]) ∉ Set.range emb ∧
          R.src (trail e he)[i + 1] = R.src (R.α (trail e he)[i])) →
      (∀ e₁ (h1 : e₁ ∈ E_keep) e₂ (h2 : e₂ ∈ E_keep)
         (i : Fin (trail e₁ h1).length) (j : Fin (trail e₂ h2).length),
         s((trail e₁ h1)[i.1], R.α (trail e₁ h1)[i.1]) = s((trail e₂ h2)[j.1], R.α (trail e₂ h2)[j.1]) →
         e₁ = e₂ ∧ i.1 = j.1) →
      (∀ e₁ (h1 : e₁ ∈ E_keep) e₂ (h2 : e₂ ∈ E_keep)
         (i₁ i₂ : ℕ) (hi1 : i₁ + 1 < (trail e₁ h1).length) (hi2 : i₂ + 1 < (trail e₂ h2).length),
         R.src (R.α (trail e₁ h1)[i₁]) = R.src (R.α (trail e₂ h2)[i₂]) → e₁ = e₂ ∧ i₁ = i₂) →
      E_keep.card ≤ 3 * S.card := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W D _ _ _ _ R emb trail hm hP hemb_inj htrails hdisj hno_share
    -- Step 1: If there is any unused dart `d₀` (neither `d₀` nor `R.α d₀` appears in any trail), delete it!
    by_cases hunused : ∃ d₀ : D, ∀ e (he : e ∈ E_keep) (i : ℕ) (hi : i < (trail e he).length),
        (trail e he)[i] ≠ d₀ ∧ (trail e he)[i] ≠ R.α d₀
    · rcases hunused with ⟨d₀, hd₀⟩
      set S₀ : Finset D := {d₀, R.α d₀}
      set R' := R.deleteEdge d₀
      have hP' : R'.IsPlanar := rotSys_deleteEdge_planar R d₀ hP
      have hlt : Fintype.card W + Fintype.card {d : D // d ∉ S₀} < m := by
        have h1 := card_subtype_notMem S₀
        have h2 : S₀.card = 2 := Finset.card_pair (R.α_ne d₀).symm
        omega
      let trail' : ∀ e ∈ E_keep, List {d : D // d ∉ S₀} := fun e he =>
        (trail e he).pmap (fun d hd => ⟨d, hd⟩) (fun d hd => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
          simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact hd₀ e he j hj)
      apply ih _ hlt R' emb trail' rfl hP' hemb_inj
      · intro e he
        rcases htrails e he with ⟨u, v, he_uv, hne, hhead, hlast, hstep⟩
        have hne' : trail' e he ≠ [] := by simp [trail', hne]
        refine ⟨u, v, he_uv, hne', ?_, ?_, ?_⟩
        · change R.src ((trail' e he).head hne').1 = emb u
          rw [List.head_eq_getElem_zero]; simp only [trail', List.getElem_pmap]
          rw [← List.head_eq_getElem_zero hne]; exact hhead
        · change R.src (R.α ((trail' e he).getLast hne').1) = emb v
          rw [List.getLast_eq_getElem hne']; simp only [trail', List.getElem_pmap, List.length_pmap]
          rw [← List.getLast_eq_getElem hne]; exact hlast
        · intro i hi
          have hi' : i + 1 < (trail e he).length := by simp [trail'] at hi; exact hi
          simpa [R', RotSys.deleteEdge, trail'] using hstep i hi'
      · intro e₁ h1 e₂ h2 i j heq
        have hval : s(((trail' e₁ h1)[i.1]).1, R.α ((trail' e₁ h1)[i.1]).1) =
            s(((trail' e₂ h2)[j.1]).1, R.α ((trail' e₂ h2)[j.1]).1) := sym2_val_eq_of_eq heq
        have h1' : i.1 < (trail e₁ h1).length := by have := i.2; simp [trail'] at this; exact this
        have h2' : j.1 < (trail e₂ h2).length := by have := j.2; simp [trail'] at this; exact this
        exact hdisj e₁ h1 e₂ h2 ⟨i.1, h1'⟩ ⟨j.1, h2'⟩ (by simpa [trail'] using hval)
      · intro e₁ h1 e₂ h2 i₁ i₂ hi1 hi2 hsame
        have h1' : i₁ + 1 < (trail e₁ h1).length := by simp [trail'] at hi1; exact hi1
        have h2' : i₂ + 1 < (trail e₂ h2).length := by simp [trail'] at hi2; exact hi2
        exact hno_share e₁ h1 e₂ h2 i₁ i₂ h1' h2' (by simpa [R', RotSys.deleteEdge, trail'] using hsame)
    · -- Step 2: Every dart `d : D` belongs to `{L[i], R.α L[i]}` for a unique `(e, i)`!
      push Not at hunused
      -- Check if there is any non-real vertex `w₀ ∉ Set.range emb`!
      by_cases hnonreal : ∃ w₀ : W, w₀ ∉ Set.range emb
      · rcases hnonreal with ⟨w₀, hw₀⟩
        -- Subcase 2a: `w₀` is isolated (`∀ d, R.src d ≠ w₀`) → remove `w₀` via `rotSys_remove_iso`!
        by_cases hiso : ∀ d : D, R.src d ≠ w₀
        · let W' := {w : W // w ≠ w₀}
          let R' : RotSys W' D :=
            { src := fun d => ⟨R.src d, hiso d⟩
              α := R.α, α_invol := R.α_invol, α_ne := R.α_ne
              σ := R.σ, σ_src := fun d => Subtype.ext (R.σ_src d)
              σ_trans := fun d₁ d₂ h => R.σ_trans d₁ d₂ (congrArg Subtype.val h) }
          have hP' : R'.IsPlanar := by
            have ⟨he, hc⟩ := rotSys_remove_iso R w₀ hiso
            change R'.eulerChar + 2 = R.eulerChar at he
            change R'.numComp + 1 = R.numComp at hc
            unfold RotSys.IsPlanar at hP ⊢; omega
          have hlt : Fintype.card W' + Fintype.card D < m := by
            have := card_subtype_ne w₀; change Fintype.card W' + 1 = Fintype.card W at this; omega
          let emb' : S → W' := fun s => ⟨emb s, fun h => hw₀ ⟨s, h⟩⟩
          apply ih _ hlt R' emb' trail rfl hP' (fun s₁ s₂ h => hemb_inj (congrArg Subtype.val h))
          · intro e he
            rcases htrails e he with ⟨u, v, he_uv, hne, hhead, hlast, hstep⟩
            refine ⟨u, v, he_uv, hne, Subtype.ext hhead, Subtype.ext hlast, fun i hi =>
              ⟨fun ⟨s, hs⟩ => (hstep i hi).1 ⟨s, congrArg Subtype.val hs⟩, Subtype.ext (hstep i hi).2⟩⟩
          · exact hdisj
          · intro e₁ h1 e₂ h2 i₁ i₂ hi1 hi2 hsame
            exact hno_share e₁ h1 e₂ h2 i₁ i₂ hi1 hi2 (congrArg Subtype.val hsame)
        · -- Subcase 2b: `w₀` has an incident dart → it MUST be an internal vertex of a unique `(e₀, i₀)` with degree 2!
          push Not at hiso
          rcases hiso with ⟨d_inc, hd_inc⟩
          obtain ⟨e₀, he₀, i_inc, hi_inc, hd_case⟩ := hunused d_inc
          rcases htrails e₀ he₀ with ⟨u₀, v₀, he₀_uv, hne₀, hhead₀, hlast₀, hstep₀⟩
          -- Find index `i₀` with `i₀ + 1 < (trail e₀ he₀).length` and `R.src (R.α L[i₀]) = w₀`!
          have hex_i0 : ∃ i₀ : ℕ, ∃ hi₀ : i₀ + 1 < (trail e₀ he₀).length,
              R.src (R.α (trail e₀ he₀)[i₀]) = w₀ := by
            rcases Classical.or_iff_not_imp_left.mpr hd_case with h1 | h2
            · -- `L[i_inc] = d_inc`, so `R.src L[i_inc] = w₀ ∉ range emb`, hence `i_inc > 0`!
              have hpos : 0 < i_inc := by
                by_contra h0; have hi0 : i_inc = 0 := by omega
                subst hi0; apply hw₀; refine ⟨u₀, ?_⟩
                rw [← hhead₀, List.head_eq_getElem_zero hne₀, h1, hd_inc]
              refine ⟨i_inc - 1, by omega, ?_⟩
              have hst := (hstep₀ (i_inc - 1) (by omega)).2
              have hidx : i_inc - 1 + 1 = i_inc := by omega
              rw [← hst]; simp only [hidx, h1, hd_inc]
            · -- `L[i_inc] = R.α d_inc`, so `R.src (R.α L[i_inc]) = w₀ ∉ range emb`, hence `i_inc + 1 < length`!
              have hlt_l : i_inc + 1 < (trail e₀ he₀).length := by
                by_contra hge; have hil : i_inc = (trail e₀ he₀).length - 1 := by omega
                apply hw₀; refine ⟨v₀, ?_⟩
                rw [← hlast₀, List.getLast_eq_getElem hne₀]
                have hidx_l : (trail e₀ he₀).length - 1 = i_inc := hil.symm
                simp only [hidx_l, h2, R.α_invol, hd_inc]
              exact ⟨i_inc, hlt_l, by rw [h2, R.α_invol, hd_inc]⟩
          rcases hex_i0 with ⟨i₀, hi₀, hw₀_eq⟩
          set L := trail e₀ he₀
          set d₁ := R.α L[i₀]
          set d₂ := L[i₀ + 1]
          have hd1_src : R.src d₁ = w₀ := hw₀_eq
          have hd2_src : R.src d₂ = w₀ := (hstep₀ i₀ hi₀).2.trans hw₀_eq
          have hd12 : d₁ ≠ d₂ := by
            intro h
            have h' : R.α (trail e₀ he₀)[i₀] = (trail e₀ he₀)[i₀ + 1] := h
            have hEq := (hdisj e₀ he₀ e₀ he₀ ⟨i₀, by omega⟩ ⟨i₀ + 1, hi₀⟩
              (by rw [← h', R.α_invol, Sym2.eq_swap])).2
            dsimp at hEq; omega
          -- Every dart `z` with `R.src z = w₀` MUST be `d₁` or `d₂`!
          have hfiber : ∀ z : D, R.src z = w₀ ↔ z = d₁ ∨ z = d₂ := by
            intro z; constructor
            · intro hz
              obtain ⟨e, he, j, hj, hzc⟩ := hunused z
              rcases htrails e he with ⟨u, v, _, hne_e, hhead_e, hlast_e, hstep_e⟩
              rcases Classical.or_iff_not_imp_left.mpr hzc with h1 | h2
              · have hpos : 0 < j := by
                  by_contra h0; have hj0 : j = 0 := by omega
                  subst hj0; apply hw₀; exact ⟨u, by rw [← hhead_e, List.head_eq_getElem_zero hne_e, h1, hz]⟩
                have hsame_w : R.src (R.α (trail e he)[j - 1]) = R.src (R.α L[i₀]) := by
                  have hst := (hstep_e (j - 1) (by omega)).2
                  have hidx : j - 1 + 1 = j := by omega
                  rw [← hst, hw₀_eq]; simp only [hidx, h1, hz]
                obtain ⟨rfl, hj_eq⟩ := hno_share e he e₀ he₀ (j - 1) i₀ (by omega) hi₀ hsame_w
                right; rw [← h1]
                have hidx_j : j = i₀ + 1 := by omega
                change (trail e he)[j] = (trail e he)[i₀ + 1]
                simp only [hidx_j]
              · have hlt_l : j + 1 < (trail e he).length := by
                  by_contra hge; have hjl : j = (trail e he).length - 1 := by omega
                  apply hw₀; refine ⟨v, ?_⟩
                  rw [← hlast_e, List.getLast_eq_getElem hne_e]
                  have hidx_l : (trail e he).length - 1 = j := hjl.symm
                  simp only [hidx_l, h2, R.α_invol, hz]
                have hsame_w : R.src (R.α (trail e he)[j]) = R.src (R.α L[i₀]) := by
                  rw [h2, R.α_invol, hz, hw₀_eq]
                obtain ⟨rfl, rfl⟩ := hno_share e he e₀ he₀ j i₀ hlt_l hi₀ hsame_w
                left; rw [← R.α_invol z, ← h2]
            · rintro (rfl | rfl)
              · exact hd1_src
              · exact hd2_src
          -- Check `R.src (R.α d₁) ≠ w₀` and `R.src (R.α d₂) ≠ w₀`!
          have hsrc1 : R.src (R.α d₁) ≠ w₀ := by
            intro h; rcases (hfiber (R.α d₁)).mp h with h1 | h2
            · exact R.α_ne d₁ h1
            · have h2' : (trail e₀ he₀)[i₀] = (trail e₀ he₀)[i₀ + 1] := by
                simpa [d₁, d₂, L, R.α_invol] using h2
              have hEq := (hdisj e₀ he₀ e₀ he₀ ⟨i₀, by omega⟩ ⟨i₀ + 1, hi₀⟩ (by rw [h2'])).2
              dsimp at hEq; omega
          have hsrc2 : R.src (R.α d₂) ≠ w₀ := by
            intro h; rcases (hfiber (R.α d₂)).mp h with h1 | h2
            · have h1' : (trail e₀ he₀)[i₀ + 1] = (trail e₀ he₀)[i₀] := R.α.injective h1
              have hEq := (hdisj e₀ he₀ e₀ he₀ ⟨i₀, by omega⟩ ⟨i₀ + 1, hi₀⟩ (by rw [h1'])).2
              dsimp at hEq; omega
            · exact R.α_ne d₂ h2
          -- Smooth `w₀` via `rotSys_smooth_deg2_planar`!
          obtain ⟨R', hsrc', hα', _, heul', hcomp'⟩ :=
            rotSys_smooth_deg2_planar R w₀ d₁ d₂ hd12 hfiber hsrc1 hsrc2
          have hP' : R'.IsPlanar := by unfold RotSys.IsPlanar at hP ⊢; omega
          let W' := {w : W // w ≠ w₀}
          let S₀ : Finset D := {d₁, d₂}
          let D' := {d : D // d ∉ S₀}
          have hlt : Fintype.card W' + Fintype.card D' < m := by
            have h1 := card_subtype_ne w₀; change Fintype.card W' + 1 = Fintype.card W at h1
            have h2 := card_subtype_notMem S₀; change Fintype.card D' + S₀.card = Fintype.card D at h2
            omega
          let emb' : S → W' := fun s => ⟨emb s, fun h => hw₀ ⟨s, h⟩⟩
          -- All darts of all trails except `L[i₀ + 1]` are NOT in `S₀ = {R.α L[i₀], L[i₀ + 1]}`!
          have hnotS0 : ∀ e (he : e ∈ E_keep) (j : ℕ) (hj : j < (trail e he).length),
              (e ≠ e₀ ∨ j ≠ i₀ + 1) → (trail e he)[j] ∉ S₀ := by
            intro e he j hj hcond hm
            simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2
            · by_cases hsame_e : e = e₀ ∧ j = i₀
              · rcases hsame_e with ⟨rfl, rfl⟩; exact R.α_ne (trail e he)[j] h1.symm
              · have h1' : (trail e he)[j] = R.α (trail e₀ he₀)[i₀] := h1
                have := hdisj e he e₀ he₀ ⟨j, hj⟩ ⟨i₀, by omega⟩ (by rw [h1', R.α_invol, Sym2.eq_swap])
                exact hsame_e this
            · have h2' : (trail e he)[j] = (trail e₀ he₀)[i₀ + 1] := h2
              have := hdisj e he e₀ he₀ ⟨j, hj⟩ ⟨i₀ + 1, hi₀⟩ (by rw [h2'])
              rcases hcond with h | h
              · exact h this.1
              · exact h this.2
          let L_short : List D := L.take (i₀ + 1) ++ L.drop (i₀ + 2)
          have hL_short_notS0 : ∀ d ∈ L_short, d ∉ S₀ := by
            intro d hd; rcases List.mem_append.mp hd with h1 | h2
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h1
              have hjlt : j < i₀ + 1 := by simp only [List.length_take] at hj; omega
              rw [List.getElem_take]; exact hnotS0 e₀ he₀ j (by omega) (Or.inr (by omega))
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
              have hjlt : i₀ + 2 + j < L.length := by simp only [List.length_drop] at hj; omega
              rw [List.getElem_drop]; exact hnotS0 e₀ he₀ (i₀ + 2 + j) hjlt (Or.inr (by omega))
          let liftList : ∀ (M : List D), (∀ d ∈ M, d ∉ S₀) → List D' :=
            fun M hM => M.pmap (fun d hd => ⟨d, hd⟩) hM
          let trail' : ∀ e ∈ E_keep, List D' := fun e he =>
            if h : e = e₀ then liftList L_short hL_short_notS0
            else liftList (trail e he) (fun d hd => by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
              exact hnotS0 e he j hj (Or.inl h))
          have hα_plain : ∀ (z : D') (e : Sym2 V) (he : e ∈ E_keep) (j : ℕ) (hj : j < (trail e he).length),
              z.1 = (trail e he)[j] → (e ≠ e₀ ∨ (j ≠ i₀ ∧ j ≠ i₀ + 1)) → (R'.α z).1 = R.α (trail e he)[j] := by
            intro z e he j hj hz hcond
            rw [hα' z, hz]
            dsimp only [d₁, d₂]
            rw [R.α_invol]
            have hne1 : (trail e he)[j] ≠ L[i₀] := by
              intro h; have := hdisj e he e₀ he₀ ⟨j, hj⟩ ⟨i₀, by omega⟩ (by rw [h])
              rcases hcond with hc | ⟨hc, _⟩
              · exact hc this.1
              · exact hc this.2
            have hne2 : (trail e he)[j] ≠ R.α L[i₀ + 1] := by
              intro h; have := hdisj e he e₀ he₀ ⟨j, hj⟩ ⟨i₀ + 1, hi₀⟩ (by rw [h, R.α_invol, Sym2.eq_swap])
              rcases hcond with hc | ⟨_, hc⟩
              · exact hc this.1
              · exact hc this.2
            simp only [hne1, hne2, ↓reduceIte]
          have hα_mid : ∀ z : D', z.1 = L[i₀] → (R'.α z).1 = R.α L[i₀ + 1] := by
            intro z hz; rw [hα' z, hz]; dsimp only [d₁, d₂]; rw [R.α_invol]; simp only [↓reduceIte]
          apply ih _ hlt R' emb' trail' rfl hP' (fun s₁ s₂ h => hemb_inj (congrArg Subtype.val h))
          · intro e he
            by_cases hee : e = e₀
            · cases hee
              refine ⟨u₀, v₀, he₀_uv, ?_⟩
              simp only [trail', eq_self, ↓reduceDIte]
              have hlen_s : L_short.length = L.length - 1 := by
                simp only [L_short, List.length_append, List.length_take, List.length_drop]; omega
              have hne_s : liftList L_short hL_short_notS0 ≠ [] := by
                intro h; have := congrArg List.length h
                simp only [liftList, List.length_pmap, List.length_nil] at this; omega
              have hget_s : ∀ j (hj : j < (liftList L_short hL_short_notS0).length),
                  ((liftList L_short hL_short_notS0)[j]).1 =
                    if j ≤ i₀ then L[j]'(by simp [liftList] at hj; omega)
                    else L[j + 1]'(by simp [liftList] at hj; omega) := by
                intro j hj; simp only [liftList, List.getElem_pmap, L_short]
                by_cases hle : j ≤ i₀
                · simp only [hle, ↓reduceIte]
                  rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
                · simp only [hle, ↓reduceIte]
                  rw [List.getElem_append_right (by simp [List.length_take]; omega), List.getElem_drop]
                  congr 1; simp only [List.length_take]; omega
              refine ⟨hne_s, ?_, ?_, ?_⟩
              · apply Subtype.ext; rw [hsrc']
                have h0 : ((liftList L_short hL_short_notS0).head hne_s).1 = L[0]'(by omega) := by
                  rw [List.head_eq_getElem_zero, hget_s 0 _]; simp only [Nat.zero_le, ↓reduceIte]
                rw [h0, ← List.head_eq_getElem_zero hne₀]; exact hhead₀
              · apply Subtype.ext; rw [hsrc', List.getLast_eq_getElem hne_s]
                set lj := (liftList L_short hL_short_notS0).length - 1
                have hlj : lj = L.length - 2 := by simp only [lj, liftList, List.length_pmap]; omega
                by_cases htail : i₀ + 2 = L.length
                · have hv : ((liftList L_short hL_short_notS0)[lj]'(by have := List.length_pos_of_ne_nil hne_s; omega)).1 = L[i₀] := by
                    rw [hget_s _ _]; simp only [show lj ≤ i₀ by omega, ↓reduceIte]
                    have h1 : lj = i₀ := by omega
                    simp only [h1]
                  rw [hα_mid _ hv]
                  have heq_l : L[i₀ + 1] = L.getLast hne₀ := by
                    rw [List.getLast_eq_getElem]
                    have h1 : i₀ + 1 = L.length - 1 := by omega
                    simp only [h1]
                  rw [heq_l]; exact hlast₀
                · have hv : ((liftList L_short hL_short_notS0)[lj]'(by have := List.length_pos_of_ne_nil hne_s; omega)).1 = L[L.length - 1]'(by omega) := by
                    rw [hget_s _ _]; simp only [show ¬ lj ≤ i₀ by omega, ↓reduceIte]
                    have h1 : lj + 1 = L.length - 1 := by omega
                    simp only [h1]
                  have hL_len : (trail e₀ he₀).length = L.length := rfl
                  rw [hα_plain _ e₀ he₀ (L.length - 1) (by omega) hv (Or.inr ⟨by omega, by omega⟩),
                    ← List.getLast_eq_getElem hne₀]
                  exact hlast₀
              · intro j hj
                have hlen_p : (liftList L_short hL_short_notS0).length = L.length - 1 := by
                  simp only [liftList, List.length_pmap]; exact hlen_s
                have hL_len : (trail e₀ he₀).length = L.length := rfl
                have hstep_idx : ∀ (idx : ℕ) (hidx_lt : idx + 1 < L.length),
                    (R'.α (liftList L_short hL_short_notS0)[j]).1 = R.α L[idx] →
                    ((liftList L_short hL_short_notS0)[j + 1]).1 = L[idx + 1] →
                    R'.src (R'.α (liftList L_short hL_short_notS0)[j]) ∉ Set.range emb' ∧
                    R'.src (liftList L_short hL_short_notS0)[j + 1] = R'.src (R'.α (liftList L_short hL_short_notS0)[j]) := by
                  intro idx hidx_lt hα_v hnext_v
                  refine ⟨fun ⟨s, hs⟩ => (hstep₀ idx hidx_lt).1 ⟨s, (congrArg Subtype.val hs).trans (by rw [hsrc', hα_v])⟩,
                    Subtype.ext (by rw [hsrc', hsrc', hnext_v, hα_v]; exact (hstep₀ idx hidx_lt).2)⟩
                by_cases hj1 : j < i₀
                · have hv : ((liftList L_short hL_short_notS0)[j]).1 = L[j] := by
                    rw [hget_s j (by omega)]; simp only [show j ≤ i₀ by omega, ↓reduceIte]
                  exact hstep_idx j (by omega)
                    (hα_plain _ e₀ he₀ j (by omega) hv (Or.inr ⟨by omega, by omega⟩))
                    (by rw [hget_s (j + 1) (by omega)]; simp only [show j + 1 ≤ i₀ by omega, ↓reduceIte])
                · by_cases hj2 : j = i₀
                  · have hv : ((liftList L_short hL_short_notS0)[j]).1 = L[i₀] := by
                      rw [hget_s j (by omega)]; simp only [hj2, le_refl, ↓reduceIte]
                    exact hstep_idx (i₀ + 1) (by omega)
                      (hα_mid _ hv)
                      (by
                        rw [hget_s (j + 1) (by omega)]; simp only [hj2, show ¬ i₀ + 1 ≤ i₀ by omega, ↓reduceIte])
                  · have hv : ((liftList L_short hL_short_notS0)[j]).1 = L[j + 1] := by
                      rw [hget_s j (by omega)]; simp only [show ¬ j ≤ i₀ by omega, ↓reduceIte]
                    exact hstep_idx (j + 1) (by omega)
                      (hα_plain _ e₀ he₀ (j + 1) (by omega) hv (Or.inr ⟨by omega, by omega⟩))
                      (by rw [hget_s (j + 1) (by omega)]; simp only [show ¬ j + 1 ≤ i₀ by omega, ↓reduceIte])
            · rcases htrails e he with ⟨u, v, he_uv, hne_e, hhead_e, hlast_e, hstep_e⟩
              refine ⟨u, v, he_uv, ?_⟩
              have hnot_e : ∀ d ∈ trail e he, d ∉ S₀ := fun d hd => by
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd; exact hnotS0 e he j hj (Or.inl hee)
              simp only [trail', hee, ↓reduceDIte]
              have hne_p : liftList (trail e he) hnot_e ≠ [] := by simp [liftList, hne_e]
              refine ⟨hne_p, Subtype.ext (by rw [hsrc', List.head_eq_getElem_zero]; simp only [liftList, List.getElem_pmap]; rw [← List.head_eq_getElem_zero hne_e]; exact hhead_e), ?_, ?_⟩
              · apply Subtype.ext; rw [hsrc', List.getLast_eq_getElem hne_p]
                have hpos_e : 0 < (trail e he).length := List.length_pos_of_ne_nil hne_e
                have hlen_p : (liftList (trail e he) hnot_e).length = (trail e he).length := by simp [liftList]
                have hv : ((liftList (trail e he) hnot_e)[(liftList (trail e he) hnot_e).length - 1]'(by omega)).1 =
                    (trail e he)[(trail e he).length - 1]'(by omega) := by
                  simp only [liftList, List.getElem_pmap, List.length_pmap]
                rw [hα_plain _ e he ((trail e he).length - 1) (by omega) hv (Or.inl hee), ← List.getLast_eq_getElem hne_e]; exact hlast_e
              · intro j hj
                have hj' : j + 1 < (trail e he).length := by simp [liftList] at hj; exact hj
                have hα_v : (R'.α (liftList (trail e he) hnot_e)[j]).1 = R.α (trail e he)[j] :=
                  hα_plain _ e he j (by omega) (by simp only [liftList, List.getElem_pmap]) (Or.inl hee)
                refine ⟨fun ⟨s, hs⟩ => (hstep_e j hj').1 ⟨s, (congrArg Subtype.val hs).trans (by rw [hsrc', hα_v])⟩,
                  Subtype.ext (by rw [hsrc', hsrc', hα_v]; simp only [liftList, List.getElem_pmap]; exact (hstep_e j hj').2)⟩
          · -- Dart-pair disjointness in `R'`!
            intro ea ha eb hb ja jb heq
            have hval : s(((trail' ea ha)[ja.1]).1, (R'.α (trail' ea ha)[ja.1]).1) =
                s(((trail' eb hb)[jb.1]).1, (R'.α (trail' eb hb)[jb.1]).1) :=
              sym2_val_eq_of_eq heq
            have hnot_ad2 : ∀ e (he : e ∈ E_keep) (j : Fin (trail' e he).length),
                ((trail' e he)[j.1]).1 ≠ R.α L[i₀ + 1] := by
              intro e he j h
              by_cases hee : e = e₀
              · cases hee
                have hL_len : (trail e₀ he₀).length = L.length := rfl
                have hjlt : j.1 < L.length - 1 := by
                  have := j.2; simp only [trail', eq_self, ↓reduceDIte, liftList, List.length_pmap, L_short,
                    List.length_append, List.length_take, List.length_drop] at this; omega
                by_cases hle : j.1 ≤ i₀
                · have hv : ((trail' e₀ he)[j.1]).1 = L[j.1]'(by omega) := by
                    simp only [trail', eq_self, ↓reduceDIte, liftList, List.getElem_pmap, L_short]
                    rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
                  rw [hv] at h
                  have hEq := (hdisj e₀ he e₀ he ⟨j.1, by omega⟩ ⟨i₀ + 1, hi₀⟩ (by rw [h, R.α_invol, Sym2.eq_swap])).2
                  dsimp at hEq; omega
                · have hv : ((trail' e₀ he)[j.1]).1 = L[j.1 + 1]'(by omega) := by
                    simp only [trail', eq_self, ↓reduceDIte, liftList, List.getElem_pmap, L_short]
                    rw [List.getElem_append_right (by simp [List.length_take]; omega), List.getElem_drop]
                    have hidx : i₀ + 2 + (j.1 - (L.take (i₀ + 1)).length) = j.1 + 1 := by simp [List.length_take]; omega
                    simp only [hidx]
                  rw [hv] at h
                  have hEq := (hdisj e₀ he e₀ he ⟨j.1 + 1, by omega⟩ ⟨i₀ + 1, hi₀⟩ (by rw [h, R.α_invol, Sym2.eq_swap])).2
                  dsimp at hEq; omega
              · have hjlt : j.1 < (trail e he).length := by
                  have := j.2; simp only [trail', hee, ↓reduceDIte, liftList, List.length_pmap] at this; exact this
                have hv : ((trail' e he)[j.1]).1 = (trail e he)[j.1] := by simp [trail', hee, ↓reduceDIte, liftList]
                rw [hv] at h
                exact hee (hdisj e he e₀ he₀ ⟨j.1, hjlt⟩ ⟨i₀ + 1, hi₀⟩ (by rw [h, R.α_invol, Sym2.eq_swap])).1
            have hsame_orig : s(((trail' ea ha)[ja.1]).1, R.α ((trail' ea ha)[ja.1]).1) =
                s(((trail' eb hb)[jb.1]).1, R.α ((trail' eb hb)[jb.1]).1) := by
              rw [Sym2.eq_iff] at hval
              rcases hval with ⟨hd, _⟩ | ⟨h1, _⟩
              · rw [hd]
              · rw [hα' (trail' eb hb)[jb.1]] at h1
                dsimp only [d₁, d₂] at h1
                rw [R.α_invol] at h1
                by_cases hc1 : ((trail' eb hb)[jb.1]).1 = L[i₀]
                · simp only [hc1, ↓reduceIte] at h1
                  exact absurd h1 (hnot_ad2 ea ha ja)
                · have hc2 : ((trail' eb hb)[jb.1]).1 ≠ R.α L[i₀ + 1] := hnot_ad2 eb hb jb
                  simp only [hc1, hc2, ↓reduceIte] at h1
                  rw [h1, R.α_invol, Sym2.eq_swap]
            have hback : ∀ e (he : e ∈ E_keep) (j : Fin (trail' e he).length),
                ∃ idx : Fin (trail e he).length,
                  ((trail' e he)[j.1]).1 = (trail e he)[idx.1] ∧
                  (e = e₀ → idx.1 = if j.1 ≤ i₀ then j.1 else j.1 + 1) ∧
                  (e ≠ e₀ → idx.1 = j.1) := by
              intro e he j
              by_cases hee : e = e₀
              · cases hee
                have hL_len : (trail e₀ he₀).length = L.length := rfl
                have hjlt : j.1 < L.length - 1 := by
                  have := j.2; simp only [trail', eq_self, ↓reduceDIte, liftList, List.length_pmap, L_short,
                    List.length_append, List.length_take, List.length_drop] at this; omega
                refine ⟨⟨if j.1 ≤ i₀ then j.1 else j.1 + 1, by split_ifs <;> omega⟩, ?_, fun _ => rfl, fun h => (h rfl).elim⟩
                have hlen_tk : (L.take (i₀ + 1)).length = i₀ + 1 := List.length_take_of_le (by omega)
                by_cases hle : j.1 ≤ i₀
                · simp only [trail', eq_self, ↓reduceDIte, liftList, List.getElem_pmap, L_short, hle, ↓reduceIte]
                  rw [List.getElem_append_left (by rw [hlen_tk]; omega), List.getElem_take]
                · simp only [trail', eq_self, ↓reduceDIte, liftList, List.getElem_pmap, L_short, hle, ↓reduceIte]
                  rw [List.getElem_append_right (by rw [hlen_tk]; omega), List.getElem_drop]
                  have hidx : i₀ + 2 + (j.1 - (L.take (i₀ + 1)).length) = j.1 + 1 := by rw [hlen_tk]; omega
                  simp only [hidx]; rfl
              · refine ⟨⟨j.1, by have := j.2; simp only [trail', hee, ↓reduceDIte, liftList, List.length_pmap] at this; exact this⟩,
                  by simp [trail', hee, ↓reduceDIte, liftList], fun h => (hee h).elim, fun _ => rfl⟩
            obtain ⟨idxa, hva, ha_0, ha_ne⟩ := hback ea ha ja
            obtain ⟨idxb, hvb, hb_0, hb_ne⟩ := hback eb hb jb
            rw [hva, hvb] at hsame_orig
            obtain ⟨rfl, hidx_eq⟩ := hdisj ea ha eb hb idxa idxb hsame_orig
            refine ⟨rfl, ?_⟩
            by_cases hee : ea = e₀
            · have h1 := ha_0 hee; have h2 := hb_0 hee; split_ifs at h1 h2 <;> omega
            · have h1 := ha_ne hee; have h2 := hb_ne hee; omega
          · -- Internal-vertex disjointness in `R'`!
            intro ea ha eb hb ia ib hia hib hsame
            have hback_w : ∀ e (he : e ∈ E_keep) (j : ℕ) (hj : j + 1 < (trail' e he).length),
                ∃ idx : ℕ, ∃ hidx : idx + 1 < (trail e he).length,
                  (R'.src (R'.α (trail' e he)[j])).1 = R.src (R.α (trail e he)[idx]) ∧
                  (e = e₀ → idx = if j < i₀ then j else j + 1) ∧
                  (e ≠ e₀ → idx = j) := by
              intro e he j hj
              by_cases hee : e = e₀
              · cases hee
                have hL_len : (trail e₀ he₀).length = L.length := rfl
                have hjlt : j + 1 < L.length - 1 := by
                  simp only [trail', eq_self, ↓reduceDIte, liftList, List.length_pmap, L_short,
                    List.length_append, List.length_take, List.length_drop] at hj; omega
                by_cases h1 : j < i₀
                · refine ⟨j, by omega, ?_, fun _ => by simp only [h1, ↓reduceIte], fun h => (h rfl).elim⟩
                  rw [hsrc']; congr 1
                  have hv : ((trail' e₀ he)[j]).1 = L[j] := by
                    simp only [trail', eq_self, ↓reduceDIte, liftList, List.getElem_pmap, L_short]
                    rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
                  exact hα_plain _ e₀ he j (by omega) hv (Or.inr ⟨by omega, by omega⟩)
                · by_cases h2 : j = i₀
                  · refine ⟨i₀ + 1, by omega, ?_, fun _ => by simp only [h2, lt_irrefl, ↓reduceIte], fun h => (h rfl).elim⟩
                    rw [hsrc']; congr 1
                    have hv : ((trail' e₀ he)[j]).1 = L[i₀] := by
                      simp only [trail', eq_self, ↓reduceDIte, liftList, List.getElem_pmap, L_short]
                      rw [List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
                      simp only [h2]
                    exact hα_mid _ hv
                  · refine ⟨j + 1, by omega, ?_, fun _ => by simp only [h1, ↓reduceIte], fun h => (h rfl).elim⟩
                    rw [hsrc']; congr 1
                    have hv : ((trail' e₀ he)[j]).1 = L[j + 1] := by
                      simp only [trail', eq_self, ↓reduceDIte, liftList, List.getElem_pmap, L_short]
                      rw [List.getElem_append_right (by simp [List.length_take]; omega), List.getElem_drop]
                      have hidx : i₀ + 2 + (j - (L.take (i₀ + 1)).length) = j + 1 := by simp [List.length_take]; omega
                      simp only [hidx]
                    exact hα_plain _ e₀ he (j + 1) (by omega) hv (Or.inr ⟨by omega, by omega⟩)
              · have hjlt : j + 1 < (trail e he).length := by
                  simp only [trail', hee, ↓reduceDIte, liftList, List.length_pmap] at hj; exact hj
                refine ⟨j, hjlt, ?_, fun h => (hee h).elim, fun _ => rfl⟩
                rw [hsrc']; congr 1
                have hv : ((trail' e he)[j]).1 = (trail e he)[j] := by simp [trail', hee, ↓reduceDIte, liftList]
                exact hα_plain _ e he j (by omega) hv (Or.inl hee)
            obtain ⟨idxa, hidxa, hwa, ha_0, ha_ne⟩ := hback_w ea ha ia hia
            obtain ⟨idxb, hidxb, hwb, hb_0, hb_ne⟩ := hback_w eb hb ib hib
            obtain ⟨rfl, hidx_eq⟩ := hno_share ea ha eb hb idxa idxb hidxa hidxb
              (hwa.symm.trans ((congrArg Subtype.val hsame).trans hwb))
            refine ⟨rfl, ?_⟩
            by_cases hee : ea = e₀
            · have h1 := ha_0 hee; have h2 := hb_0 hee; split_ifs at h1 h2 <;> omega
            · have h1 := ha_ne hee; have h2 := hb_ne hee; omega
      · -- Step 3 (Base case!): Every vertex in `W` is in `range emb` AND every dart is used by a unique trail of length 1!
        push Not at hnonreal
        -- Every trail has length 1 (no internal vertices possible since `Set.range emb = univ`!)
        have hlen1 : ∀ e (he : e ∈ E_keep), (trail e he).length = 1 := by
          intro e he
          rcases htrails e he with ⟨_, _, _, hne, _, _, hstep⟩
          have hpos : 0 < (trail e he).length := List.length_pos_of_ne_nil hne
          by_contra hne1
          have h2 : 0 + 1 < (trail e he).length := by omega
          exact (hstep 0 h2).1 (hnonreal _)
        -- Every dart `d : D` belongs to a unique `e ∈ E_keep` (`d = (trail e he)[0]` or `d = R.α (trail e he)[0]`)!
        have hD_card : Fintype.card D = 2 * E_keep.card := by
          -- Bijection `E_keep × Bool ≃ D` via `(e, false) ↦ L[0]`, `(e, true) ↦ R.α L[0]`!
          have hcard : (E_keep.attach ×ˢ ({false, true} : Finset Bool)).card = (Finset.univ : Finset D).card := by
            refine Finset.card_bij
              (fun p _ => if p.2 then R.α ((trail p.1.1 p.1.2)[0]'(by rw [hlen1]; omega))
                          else (trail p.1.1 p.1.2)[0]'(by rw [hlen1]; omega))
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · rintro ⟨⟨e₁, h1⟩, b₁⟩ _ ⟨⟨e₂, h2⟩, b₂⟩ _ heq
              dsimp at heq
              have hp : s((trail e₁ h1)[0]'(by rw [hlen1]; omega), R.α ((trail e₁ h1)[0]'(by rw [hlen1]; omega))) =
                  s((trail e₂ h2)[0]'(by rw [hlen1]; omega), R.α ((trail e₂ h2)[0]'(by rw [hlen1]; omega))) := by
                cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
                · rw [heq]
                · rw [heq, R.α_invol, Sym2.eq_swap]
                · rw [← heq, R.α_invol, Sym2.eq_swap]
                · rw [R.α.injective heq]
              have he_eq := (hdisj e₁ h1 e₂ h2 ⟨0, by rw [hlen1]; omega⟩ ⟨0, by rw [hlen1]; omega⟩ hp).1
              subst he_eq
              refine Prod.ext (Subtype.ext rfl) ?_
              cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
              · rfl
              · exact absurd heq (R.α_ne _).symm
              · exact absurd heq (R.α_ne _)
              · rfl
            · intro d _
              obtain ⟨e, he, j, hj, hdc⟩ := hunused d
              have hj0 : j = 0 := by rw [hlen1 e he] at hj; omega
              subst hj0
              rcases Classical.or_iff_not_imp_left.mpr hdc with h1 | h2
              · exact ⟨(⟨e, he⟩, false), by simp, by simp [h1]⟩
              · exact ⟨(⟨e, he⟩, true), by simp, by simp [h2, R.α_invol]⟩
          rw [Finset.card_product, Finset.card_attach, Finset.card_pair (by decide), Finset.card_univ] at hcard
          omega
        -- Check `R` is loopless and simple!
        have hloopless : ∀ d : D, R.src d ≠ R.src (R.α d) := by
          intro d
          obtain ⟨e, he, j, hj, hdc⟩ := hunused d
          have hj0 : j = 0 := by rw [hlen1 e he] at hj; omega
          subst hj0
          obtain ⟨u, v, he_uv, hne, hhead, hlast, _⟩ := htrails e he
          obtain ⟨a, b, _, _, hab, he_ab⟩ := hE_sub e he
          have huv_ne : u ≠ v := by
            intro h; subst h; rw [he_uv, Sym2.eq_iff] at he_ab
            rcases he_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hab rfl
          have h0_src : R.src ((trail e he)[0]'(by rw [hlen1]; omega)) = emb u := by
            rw [← List.head_eq_getElem_zero hne]; exact hhead
          have h0_tgt : R.src (R.α ((trail e he)[0]'(by rw [hlen1]; omega))) = emb v := by
            have : (trail e he)[0]'(by rw [hlen1]; omega) = (trail e he).getLast hne := by
              rw [List.getLast_eq_getElem]; congr 1; rw [hlen1]
            rw [this]; exact hlast
          rcases Classical.or_iff_not_imp_left.mpr hdc with h1 | h2
          · rw [← h1, h0_src, h0_tgt]; exact fun h => huv_ne (hemb_inj h)
          · have h2' : d = R.α ((trail e he)[0]'(by rw [hlen1]; omega)) := by rw [h2, R.α_invol]
            rw [h2', R.α_invol, h0_tgt, h0_src]; exact fun h => huv_ne (hemb_inj h).symm
        have hsimple : ∀ d₁ d₂ : D, R.src d₁ = R.src d₂ → R.src (R.α d₁) = R.src (R.α d₂) → d₁ = d₂ := by
          intro d₁ d₂ h1 h2
          have hdart_edge : ∀ d : D, ∃ e, ∃ he : e ∈ E_keep, ∃ u v : S, e = s(u.1, v.1) ∧
              R.src d = emb u ∧ R.src (R.α d) = emb v ∧
              (d = (trail e he)[0]'(by rw [hlen1]; omega) ∨ d = R.α ((trail e he)[0]'(by rw [hlen1]; omega))) := by
            intro d
            obtain ⟨e, he, j, hj, hdc⟩ := hunused d
            have hj0 : j = 0 := by rw [hlen1 e he] at hj; omega
            subst hj0
            obtain ⟨u, v, he_uv, hne, hhead, hlast, _⟩ := htrails e he
            have h0_src : R.src ((trail e he)[0]'(by rw [hlen1]; omega)) = emb u := by
              rw [← List.head_eq_getElem_zero hne]; exact hhead
            have h0_tgt : R.src (R.α ((trail e he)[0]'(by rw [hlen1]; omega))) = emb v := by
              have : (trail e he)[0]'(by rw [hlen1]; omega) = (trail e he).getLast hne := by
                rw [List.getLast_eq_getElem]; congr 1; rw [hlen1]
              rw [this]; exact hlast
            rcases Classical.or_iff_not_imp_left.mpr hdc with h | h
            · exact ⟨e, he, u, v, he_uv, by rw [← h]; exact h0_src, by rw [← h]; exact h0_tgt, Or.inl h.symm⟩
            · have hd' : d = R.α ((trail e he)[0]'(by rw [hlen1]; omega)) := by rw [h, R.α_invol]
              exact ⟨e, he, v, u, by rw [he_uv, Sym2.eq_swap], by rw [hd']; exact h0_tgt,
                by rw [hd', R.α_invol]; exact h0_src, Or.inr hd'⟩
          obtain ⟨e₁, he1, u₁, v₁, he1_eq, hs1, ht1, hd1⟩ := hdart_edge d₁
          obtain ⟨e₂, he2, u₂, v₂, he2_eq, hs2, ht2, hd2⟩ := hdart_edge d₂
          have hu : u₁ = u₂ := hemb_inj (hs1.symm.trans (h1.trans hs2))
          have hv : v₁ = v₂ := hemb_inj (ht1.symm.trans (h2.trans ht2))
          subst hu; subst hv
          have he_eq : e₁ = e₂ := he1_eq.trans he2_eq.symm
          subst he_eq
          rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | h2'
          · rfl
          · exfalso; rw [h2'] at h1; exact hloopless _ h1
          · exfalso; exact hloopless _ h1.symm
          · exact h2'.symm
        have hW_card : Fintype.card W = S.card := by
          have hbij : Function.Bijective emb := ⟨hemb_inj, hnonreal⟩
          rw [← Fintype.card_coe S]
          exact (Fintype.card_of_bijective hbij).symm
        by_cases hS3 : 3 ≤ S.card
        · have hle := rotSys_simple_edge_le (Fintype.card W) R rfl (by omega) hP hloopless hsimple
          omega
        · -- `S.card ≤ 2`: `E_keep` injects into `S.powersetCard 2` via `e ↦ S.filter (· ∈ e)`, so `|E_keep| ≤ 1 ≤ 3 * |S|`!
          have hle_choose : E_keep.card ≤ S.card.choose 2 := by
            rw [← Finset.card_powersetCard 2 S]
            refine Finset.card_le_card_of_injOn (fun e => S.filter (fun v => v ∈ e)) ?_ ?_
            · intro e he
              obtain ⟨u, v, hu, hv, huv, rfl⟩ := hE_sub e he
              have heq_f : S.filter (fun z => z ∈ s(u, v)) = {u, v} := by
                ext z; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
                exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
              dsimp only; rw [heq_f, Finset.mem_coe, Finset.mem_powersetCard]
              exact ⟨fun z hz => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
                Finset.card_pair huv⟩
            · intro e₁ h1 e₂ h2 heq
              obtain ⟨u₁, v₁, hu1, hv1, huv1, rfl⟩ := hE_sub e₁ h1
              obtain ⟨u₂, v₂, hu2, hv2, huv2, rfl⟩ := hE_sub e₂ h2
              dsimp only at heq
              have hmem1 : u₁ ∈ S.filter (fun z => z ∈ s(u₂, v₂)) := by
                rw [← heq]; simp [hu1]
              have hmem2 : v₁ ∈ S.filter (fun z => z ∈ s(u₂, v₂)) := by
                rw [← heq]; simp [hv1]
              simp only [Finset.mem_filter, Sym2.mem_iff] at hmem1 hmem2
              rcases hmem1.2 with rfl | rfl <;> rcases hmem2.2 with rfl | rfl
              · exact absurd rfl huv1
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl huv1
          have hch : S.card.choose 2 ≤ 3 * S.card := by
            have : S.card ≤ 2 := by omega
            interval_cases S.card <;> decide
          omega

/-- **Crossing Number Inequality for Planar Crossing Rotation Systems:**
If a simple graph `G` on `V` admits a planar crossing representation `(R, emb, trail)`, then
`|E(G)|^3 ≤ 64 |V|^2 * |deg4NonReal R emb| + 64 |V|^3`! -/
theorem crossingRotSys_crossing_lemma {V : Type*} {W D : Type} [Fintype V] [Fintype W] [Fintype D]
    [DecidableEq V] [DecidableEq W] [DecidableEq D]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : RotSys W D) (emb : V → W) (trail : ∀ e ∈ G.edgeFinset, List D)
    (hrep : IsCrossingRep G.edgeFinset R emb trail) :
    (G.edgeFinset.card : ℝ) ^ 3 ≤
      64 * (Fintype.card V : ℝ) ^ 2 * ((deg4NonReal R emb).card : ℝ) +
      64 * (Fintype.card V : ℝ) ^ 3 := by
  classical
  -- Step 1: Uncross into `(R', emb', trail')` with no self-crossings & only vertex-disjoint crossings!
  obtain ⟨W', D', _, _, _, _, R', emb', trail', hrep', hdeg4_le, hnoself', hdisj_v'⟩ :=
    uncross_to_independent_crossings G.edgeFinset (Fintype.card D) R emb trail rfl hrep
  rcases hrep' with ⟨hP', hemb'_inj, htrails', hdisj'⟩
  -- Step 2: Define the set `C` of crossing pairs `s(e₁, e₂)` of distinct edges sharing an internal vertex in `R'`!
  let C : Finset (Sym2 (Sym2 V)) :=
    Finset.univ.filter (fun c => ∃ e₁, ∃ h1 : e₁ ∈ G.edgeFinset, ∃ e₂, ∃ h2 : e₂ ∈ G.edgeFinset,
      e₁ ≠ e₂ ∧ c = s(e₁, e₂) ∧
      ∃ (i₁ i₂ : ℕ), ∃ (hi1 : i₁ + 1 < (trail' e₁ h1).length) (hi2 : i₂ + 1 < (trail' e₂ h2).length),
        R'.src (R'.α (trail' e₁ h1)[i₁]) = R'.src (R'.α (trail' e₂ h2)[i₂]))
  -- Prove `C.card ≤ (deg4NonReal R' emb').card`!
  have hC_le : C.card ≤ (deg4NonReal R' emb').card := by
    have hpick : ∀ c ∈ C, ∃ w ∈ deg4NonReal R' emb',
        ∃ e₁, ∃ h1 : e₁ ∈ G.edgeFinset, ∃ e₂, ∃ h2 : e₂ ∈ G.edgeFinset,
          ∃ (i₁ i₂ : ℕ), ∃ (hi1 : i₁ + 1 < (trail' e₁ h1).length) (hi2 : i₂ + 1 < (trail' e₂ h2).length),
          e₁ ≠ e₂ ∧ c = s(e₁, e₂) ∧
          R'.src (R'.α (trail' e₁ h1)[i₁]) = w ∧ R'.src (R'.α (trail' e₂ h2)[i₂]) = w := by
      intro c hc
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rcases hc with ⟨e₁, h1, e₂, h2, hne, rfl, i₁, i₂, hi1, hi2, hsame⟩
      set w := R'.src (R'.α (trail' e₁ h1)[i₁])
      rcases htrails' e₁ h1 with ⟨_, _, _, _, _, _, hst1⟩
      rcases htrails' e₂ h2 with ⟨_, _, _, _, _, _, hst2⟩
      obtain ⟨hw_not, hsrc1, hdeg1⟩ := hst1 i₁ hi1
      obtain ⟨_, hsrc2, _⟩ := hst2 i₂ hi2
      rw [← hsame] at hsrc2
      have h4card : ({R'.α (trail' e₁ h1)[i₁], (trail' e₁ h1)[i₁ + 1],
          R'.α (trail' e₂ h2)[i₂], (trail' e₂ h2)[i₂ + 1]} : Finset D').card = 4 := by
        have hpair : ∀ ea (ha : ea ∈ G.edgeFinset) eb (hb : eb ∈ G.edgeFinset)
            (i j : ℕ) (hi : i < (trail' ea ha).length) (hj : j < (trail' eb hb).length),
            (ea ≠ eb ∨ i ≠ j) →
            (trail' ea ha)[i] ≠ (trail' eb hb)[j] ∧ (trail' ea ha)[i] ≠ R'.α (trail' eb hb)[j] := by
          intro ea ha eb hb i j hi hj hcond
          exact ⟨fun h => by have := hdisj' ea ha eb hb ⟨i, hi⟩ ⟨j, hj⟩ (by rw [h]); rcases hcond with hc | hc; exact hc this.1; exact hc this.2,
            fun h => by have := hdisj' ea ha eb hb ⟨i, hi⟩ ⟨j, hj⟩ (by rw [h, R'.α_invol, Sym2.eq_swap]); rcases hcond with hc | hc; exact hc this.1; exact hc this.2⟩
        have h01 := (hpair e₁ h1 e₁ h1 (i₁ + 1) i₁ hi1 (by omega) (Or.inr (by omega))).2.symm
        have h02 : R'.α (trail' e₁ h1)[i₁] ≠ R'.α (trail' e₂ h2)[i₂] := fun h =>
          (hpair e₁ h1 e₂ h2 i₁ i₂ (by omega) (by omega) (Or.inl hne)).1 (R'.α.injective h)
        have h03 : R'.α (trail' e₁ h1)[i₁] ≠ (trail' e₂ h2)[i₂ + 1] := fun h =>
          (hpair e₁ h1 e₂ h2 i₁ (i₂ + 1) (by omega) hi2 (Or.inl hne)).2 (by rw [← h, R'.α_invol])
        have h12 := (hpair e₁ h1 e₂ h2 (i₁ + 1) i₂ hi1 (by omega) (Or.inl hne)).2
        have h13 := (hpair e₁ h1 e₂ h2 (i₁ + 1) (i₂ + 1) hi1 hi2 (Or.inl hne)).1
        have h23 := (hpair e₂ h2 e₂ h2 (i₂ + 1) i₂ hi2 (by omega) (Or.inr (by omega))).2.symm
        rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      have hdeg4 : (Finset.univ.filter (fun z : D' => R'.src z = w)).card = 4 := by
        have hsub : ({R'.α (trail' e₁ h1)[i₁], (trail' e₁ h1)[i₁ + 1],
            R'.α (trail' e₂ h2)[i₂], (trail' e₂ h2)[i₂ + 1]} : Finset D') ⊆
            Finset.univ.filter (fun z : D' => R'.src z = w) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hz with rfl | rfl | rfl | rfl
          · exact rfl
          · exact hsrc1
          · exact hsame.symm
          · exact hsrc2
        have hge := Finset.card_le_card hsub; rw [h4card] at hge
        rcases hdeg1 with ⟨h2, _⟩ | ⟨h4, _⟩
        · change (Finset.univ.filter (fun z : D' => R'.src z = w)).card = 2 at h2; omega
        · exact h4
      refine ⟨w, ?_, e₁, h1, e₂, h2, i₁, i₂, hi1, hi2, hne, rfl, rfl, hsame.symm⟩
      simp only [deg4NonReal, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_exists]
      exact ⟨fun v hv => hw_not ⟨v, hv⟩, hdeg4⟩
    -- Map each `c ∈ C` to `w(c) ∈ deg4NonReal R' emb'` and show it is injective (since `deg(w) = 4` holds at most 2 trails!)
    rw [← Finset.card_attach (s := C)]
    refine Finset.card_le_card_of_injOn (fun c : {x // x ∈ C} => (hpick c.1 c.2).choose) ?_ ?_
    · intro c _; exact (hpick c.1 c.2).choose_spec.1
    · intro c₁ _ c₂ _ heq
      apply Subtype.ext
      rcases c₁ with ⟨c₁, hc1⟩; rcases c₂ with ⟨c₂, hc2⟩
      dsimp only at heq ⊢
      obtain ⟨hw1_mem, e₁, h1, e₂, h2, i₁, i₂, hi1, hi2, hne12, rfl, hs1, hs2⟩ := (hpick c₁ hc1).choose_spec
      obtain ⟨_, e₃, h3, e₄, h4, i₃, i₄, hi3, hi4, hne34, rfl, hs3, hs4⟩ := (hpick c₂ hc2).choose_spec
      rw [← heq] at hs3 hs4
      set w := (hpick s(e₁, e₂) hc1).choose
      have hdeg4 : (Finset.univ.filter (fun z : D' => R'.src z = w)).card = 4 := (Finset.mem_filter.mp hw1_mem).2.2
      have hsub_4 : ({R'.α (trail' e₁ h1)[i₁], (trail' e₁ h1)[i₁ + 1],
          R'.α (trail' e₂ h2)[i₂], (trail' e₂ h2)[i₂ + 1]} : Finset D') =
          Finset.univ.filter (fun z : D' => R'.src z = w) := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases htrails' e₁ h1 with ⟨_, _, _, _, _, _, hst1⟩
          rcases htrails' e₂ h2 with ⟨_, _, _, _, _, _, hst2⟩
          rcases hz with rfl | rfl | rfl | rfl
          · exact hs1
          · exact (hst1 i₁ hi1).2.1.trans hs1
          · exact hs2
          · exact (hst2 i₂ hi2).2.1.trans hs2
        · have hpair : ∀ ea (ha : ea ∈ G.edgeFinset) eb (hb : eb ∈ G.edgeFinset)
              (i j : ℕ) (hi : i < (trail' ea ha).length) (hj : j < (trail' eb hb).length),
              (ea ≠ eb ∨ i ≠ j) →
              (trail' ea ha)[i] ≠ (trail' eb hb)[j] ∧ (trail' ea ha)[i] ≠ R'.α (trail' eb hb)[j] := by
            intro ea ha eb hb i j hi hj hcond
            exact ⟨fun h => by have := hdisj' ea ha eb hb ⟨i, hi⟩ ⟨j, hj⟩ (by rw [h]); rcases hcond with hc | hc; exact hc this.1; exact hc this.2,
              fun h => by have := hdisj' ea ha eb hb ⟨i, hi⟩ ⟨j, hj⟩ (by rw [h, R'.α_invol, Sym2.eq_swap]); rcases hcond with hc | hc; exact hc this.1; exact hc this.2⟩
          have h01 := (hpair e₁ h1 e₁ h1 (i₁ + 1) i₁ hi1 (by omega) (Or.inr (by omega))).2.symm
          have h02 : R'.α (trail' e₁ h1)[i₁] ≠ R'.α (trail' e₂ h2)[i₂] := fun h =>
            (hpair e₁ h1 e₂ h2 i₁ i₂ (by omega) (by omega) (Or.inl hne12)).1 (R'.α.injective h)
          have h03 : R'.α (trail' e₁ h1)[i₁] ≠ (trail' e₂ h2)[i₂ + 1] := fun h =>
            (hpair e₁ h1 e₂ h2 i₁ (i₂ + 1) (by omega) hi2 (Or.inl hne12)).2 (by rw [← h, R'.α_invol])
          have h12 := (hpair e₁ h1 e₂ h2 (i₁ + 1) i₂ hi1 (by omega) (Or.inl hne12)).2
          have h13 := (hpair e₁ h1 e₂ h2 (i₁ + 1) (i₂ + 1) hi1 hi2 (Or.inl hne12)).1
          have h23 := (hpair e₂ h2 e₂ h2 (i₂ + 1) i₂ hi2 (by omega) (Or.inr (by omega))).2.symm
          rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
            Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]; omega
      have hmem_e : ∀ e (he : e ∈ G.edgeFinset) (j : ℕ) (hj : j + 1 < (trail' e he).length),
          R'.src (R'.α (trail' e he)[j]) = w → e = e₁ ∨ e = e₂ := by
        intro e he j hj hsw
        have hm : R'.α (trail' e he)[j] ∈ ({R'.α (trail' e₁ h1)[i₁], (trail' e₁ h1)[i₁ + 1],
            R'.α (trail' e₂ h2)[i₂], (trail' e₂ h2)[i₂ + 1]} : Finset D') := by rw [hsub_4]; simp [hsw]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exact Or.inl (hdisj' e he e₁ h1 ⟨j, by omega⟩ ⟨i₁, by omega⟩ (by rw [R'.α.injective h])).1
        · exact Or.inl (hdisj' e he e₁ h1 ⟨j, by omega⟩ ⟨i₁ + 1, hi1⟩ (by rw [← h, R'.α_invol, Sym2.eq_swap])).1
        · exact Or.inr (hdisj' e he e₂ h2 ⟨j, by omega⟩ ⟨i₂, by omega⟩ (by rw [R'.α.injective h])).1
        · exact Or.inr (hdisj' e he e₂ h2 ⟨j, by omega⟩ ⟨i₂ + 1, hi2⟩ (by rw [← h, R'.α_invol, Sym2.eq_swap])).1
      rcases hmem_e e₃ h3 i₃ hi3 hs3 with rfl | rfl <;> rcases hmem_e e₄ h4 i₄ hi4 hs4 with rfl | rfl
      · exact absurd rfl hne34
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne34
  -- Step 3: Apply `JSP000888.crossing_lemma_abstract G C`!
  have hcr := JSP000888.crossing_lemma_abstract G C
    (by
      intro c hc
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rcases hc with ⟨e₁, h1, e₂, h2, hne, rfl, i₁, i₂, hi1, hi2, hsame⟩
      rcases htrails' e₁ h1 with ⟨a₁, b₁, rfl, _⟩
      rcases htrails' e₂ h2 with ⟨a₂, b₂, rfl, _⟩
      have ha1 : G.Adj a₁ b₁ := SimpleGraph.mem_edgeFinset.mp h1
      have ha2 : G.Adj a₂ b₂ := SimpleGraph.mem_edgeFinset.mp h2
      have hnv := hdisj_v' s(a₁, b₁) h1 s(a₂, b₂) h2 hne i₁ i₂ hi1 hi2 hsame
      have h12 : a₁ ≠ b₁ := ha1.ne
      have h34 : a₂ ≠ b₂ := ha2.ne
      have h13 : a₁ ≠ a₂ := fun h => hnv a₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
      have h14 : a₁ ≠ b₂ := fun h => hnv a₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩
      have h23 : b₁ ≠ a₂ := fun h => hnv b₁ ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩
      have h24 : b₁ ≠ b₂ := fun h => hnv b₁ ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩
      refine ⟨a₁, b₁, a₂, b₂, rfl, ha1, ha2, ?_⟩
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton])
    (by
      intro S
      set E_S := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)
      set C_S := C.filter (fun c => ∀ e ∈ c, ∀ v ∈ e, v ∈ S)
      -- Pick one edge from each crossing pair `c ∈ C_S` to delete!
      have hpick_c : ∀ c ∈ C_S, ∃ e : Sym2 V, e ∈ c := by
        intro c hc
        have hcC := (Finset.mem_filter.mp hc).1
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hcC
        rcases hcC with ⟨e₁, _, _, _, _, rfl, _⟩
        exact ⟨e₁, Sym2.mem_mk_left _ _⟩
      let delE : Finset (Sym2 V) := C_S.attach.image (fun c => (hpick_c c.1 c.2).choose)
      have hdel_le : delE.card ≤ C_S.card := (Finset.card_image_le).trans (by rw [Finset.card_attach])
      let E_keep : Finset (Sym2 V) := E_S \ delE
      have hE_keep_card : E_S.card ≤ E_keep.card + delE.card := by
        have hsub : E_S ⊆ E_keep ∪ delE := fun e he => by
          by_cases hd : e ∈ delE <;> simp [E_keep, hd, he]
        have := Finset.card_le_card hsub
        have h2 := Finset.card_union_le E_keep delE
        omega
      -- Apply `crossingFree_trails_edge_le` to `E_keep` on `S`!
      have hE_keep_le : E_keep.card ≤ 3 * S.card := by
        apply crossingFree_trails_edge_le S E_keep
          (fun e he => by
            have heS := (Finset.mem_sdiff.mp he).1
            have heG := (Finset.mem_filter.mp heS).1
            have hsubS := (Finset.mem_filter.mp heS).2
            rcases htrails' e heG with ⟨u, v, rfl, _⟩
            have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
            exact ⟨u, v, hsubS u (Sym2.mem_mk_left _ _), hsubS v (Sym2.mem_mk_right _ _), hadj.ne, rfl⟩)
          (Fintype.card W' + Fintype.card D') R' (fun s : S => emb' s.1)
          (fun e he => trail' e (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1) rfl hP'
          (fun s₁ s₂ h => Subtype.ext (hemb'_inj h))
        · intro e he
          have heS := (Finset.mem_sdiff.mp he).1
          have heG := (Finset.mem_filter.mp heS).1
          have hsubS := (Finset.mem_filter.mp heS).2
          rcases htrails' e heG with ⟨u, v, he_uv, hne, hhead, hlast, hstep⟩
          have huS : u ∈ S := hsubS u (by rw [he_uv]; exact Sym2.mem_mk_left _ _)
          have hvS : v ∈ S := hsubS v (by rw [he_uv]; exact Sym2.mem_mk_right _ _)
          exact ⟨⟨u, huS⟩, ⟨v, hvS⟩, he_uv, hne, hhead, hlast, fun i hi =>
            ⟨fun ⟨s, hs⟩ => (hstep i hi).1 ⟨s.1, hs⟩, (hstep i hi).2.1⟩⟩
        · intro e₁ h1 e₂ h2 i j heq
          exact hdisj' e₁ (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
            e₂ (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1 i j heq
        · intro e₁ h1 e₂ h2 i₁ i₂ hi1 hi2 hsame
          by_cases heq_e : e₁ = e₂
          · subst heq_e; exact ⟨rfl, hnoself' e₁ _ i₁ i₂ hi1 hi2 hsame⟩
          · exfalso
            have h1S := (Finset.mem_sdiff.mp h1).1
            have h2S := (Finset.mem_sdiff.mp h2).1
            have h1G := (Finset.mem_filter.mp h1S).1
            have h2G := (Finset.mem_filter.mp h2S).1
            have hc_mem : s(e₁, e₂) ∈ C_S := by
              simp only [C_S, C, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨⟨e₁, h1G, e₂, h2G, heq_e, rfl, i₁, i₂, hi1, hi2, hsame⟩, ?_⟩
              intro e he v hv; rw [Sym2.mem_iff] at he
              rcases he with rfl | rfl
              · exact (Finset.mem_filter.mp h1S).2 v hv
              · exact (Finset.mem_filter.mp h2S).2 v hv
            have hpicked_del : (hpick_c _ hc_mem).choose ∈ delE :=
              Finset.mem_image.mpr ⟨⟨_, hc_mem⟩, Finset.mem_attach _ _, rfl⟩
            have hpicked_mem := (hpick_c _ hc_mem).choose_spec
            rw [Sym2.mem_iff] at hpicked_mem
            rcases hpicked_mem with hp | hp
            · exact (Finset.mem_sdiff.mp h1).2 (hp ▸ hpicked_del)
            · exact (Finset.mem_sdiff.mp h2).2 (hp ▸ hpicked_del)
      have hnat : E_S.card ≤ 3 * S.card + C_S.card := by omega
      exact_mod_cast hnat)
  have hC_real : (C.card : ℝ) ≤ ((deg4NonReal R emb).card : ℝ) := by exact_mod_cast (hC_le.trans hdeg4_le)
  have hnn : 0 ≤ 64 * (Fintype.card V : ℝ) ^ 2 := by positivity
  nlinarith

end JSP000528
