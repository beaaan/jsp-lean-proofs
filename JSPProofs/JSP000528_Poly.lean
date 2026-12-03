import JSPProofs.JSP000888
import JSPProofs.JSP000528_RotSys
import JSPProofs.JSP000528_Uncross
import JSPProofs.JSP000528_PolyAux
import JSPProofs.JSP000528_PolyX0

namespace JSP000528
open JSP000888
open scoped Classical

private lemma list_flatten_adj {α : Type*} (Ls : List (List α)) (k : ℕ) (hk : k + 1 < Ls.flatten.length)
    (hne_all : ∀ L ∈ Ls, L ≠ []) :
    (∃ (i : ℕ) (hi : i < Ls.length) (r : ℕ) (hr : r + 1 < Ls[i].length),
      Ls.flatten[k] = Ls[i][r] ∧ Ls.flatten[k + 1] = Ls[i][r + 1]) ∨
    (∃ (i : ℕ) (hi : i + 1 < Ls.length),
      Ls.flatten[k] = Ls[i].getLast (hne_all Ls[i] (List.getElem_mem _)) ∧
      Ls.flatten[k + 1] = Ls[i + 1].head (hne_all Ls[i + 1] (List.getElem_mem _))) := by
  induction Ls generalizing k with
  | nil => simp at hk
  | cons A rest ih =>
    have hA_ne : A ≠ [] := hne_all A List.mem_cons_self
    have hA_pos : 0 < A.length := List.length_pos_of_ne_nil hA_ne
    simp only [List.flatten_cons] at hk ⊢
    by_cases hk1 : k + 1 < A.length
    · left
      refine ⟨0, by simp, k, hk1, ?_, ?_⟩
      · rw [List.getElem_append_left (by omega)]; rfl
      · rw [List.getElem_append_left hk1]; rfl
    · by_cases hk0 : k + 1 = A.length
      · right
        have hrest_ne : rest ≠ [] := by
          intro h; subst h; simp only [List.flatten_nil, List.append_nil] at hk; omega
        have hrest0_ne : rest[0]'(List.length_pos_of_ne_nil hrest_ne) ≠ [] :=
          hne_all _ (List.mem_cons_of_mem _ (List.getElem_mem _))
        refine ⟨0, by simp [List.length_pos_of_ne_nil hrest_ne], ?_, ?_⟩
        · simp only [List.getElem_cons_zero]
          rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
          congr 1; omega
        · rw [List.getElem_append_right (by omega)]
          have h0 : k + 1 - A.length = 0 := by omega
          simp only [h0]
          cases rest with
          | nil => exact (hrest_ne rfl).elim
          | cons B rest' =>
            simp only [List.getElem_cons_zero] at hrest0_ne
            simp only [List.flatten_cons, List.getElem_cons_succ, List.getElem_cons_zero]
            rw [List.getElem_append_left (List.length_pos_of_ne_nil hrest0_ne), List.head_eq_getElem_zero]
      · have hk' : k - A.length + 1 < rest.flatten.length := by
          rw [List.length_append] at hk; omega
        rcases ih (k - A.length) hk' (fun L hL => hne_all L (List.mem_cons_of_mem _ hL)) with
          ⟨i, hi, r, hr, h1, h2⟩ | ⟨i, hi, h1, h2⟩
        · left
          refine ⟨i + 1, by simp [hi], r, hr, ?_, ?_⟩
          · rw [List.getElem_append_right (by omega)]; exact h1
          · rw [List.getElem_append_right (by omega)]
            have hidx : k + 1 - A.length = k - A.length + 1 := by omega
            simp only [hidx]; exact h2
        · right
          refine ⟨i + 1, by simp; omega, ?_, ?_⟩
          · rw [List.getElem_append_right (by omega)]; exact h1
          · rw [List.getElem_append_right (by omega)]
            have hidx : k + 1 - A.length = k - A.length + 1 := by omega
            simp only [hidx]; exact h2

private lemma list_flatten_get {α : Type*} (Ls : List (List α)) (k : ℕ) (hk : k < Ls.flatten.length) :
    ∃ (i : ℕ) (hi : i < Ls.length) (r : ℕ) (hr : r < Ls[i].length),
      Ls.flatten[k] = Ls[i][r] ∧
      ∀ (k' : ℕ) (hk' : k' < Ls.flatten.length) (i' : ℕ) (hi' : i' < Ls.length)
        (r' : ℕ) (hr' : r' < Ls[i'].length),
        (∀ a b (ha : a < Ls.length) (hb : b < Ls.length) c d (hc : c < Ls[a].length) (hd : d < Ls[b].length),
          Ls[a][c] = Ls[b][d] → a = b ∧ c = d) →
        Ls.flatten[k'] = Ls[i'][r'] → i = i' → r = r' → k = k' := by
  induction Ls generalizing k with
  | nil => simp at hk
  | cons A rest ih =>
    simp only [List.flatten_cons] at hk ⊢
    by_cases hkA : k < A.length
    · refine ⟨0, by simp, k, hkA, by rw [List.getElem_append_left hkA]; rfl, ?_⟩
      intro k' hk' i' hi' r' hr' hinj heq' h0 hr
      subst h0; subst hr
      by_cases hkA' : k' < A.length
      · rw [List.getElem_append_left hkA'] at heq'
        exact (hinj 0 0 (by simp) (by simp) k' k hkA' hkA heq').2.symm
      · rw [List.getElem_append_right (by omega)] at heq'
        obtain ⟨j, hj, s, hs, hget, _⟩ := ih (k' - A.length) (by rw [List.length_append] at hk'; omega)
        have := (hinj (j + 1) 0 (by simp [hj]) (by simp) s k hs hkA (hget.symm.trans heq')).1
        omega
    · obtain ⟨i, hi, r, hr, hget, huniq⟩ := ih (k - A.length) (by rw [List.length_append] at hk; omega)
      refine ⟨i + 1, by simp [hi], r, hr, by rw [List.getElem_append_right (by omega)]; exact hget, ?_⟩
      intro k' hk' i' hi' r' hr' hinj heq' hi_eq hr_eq
      subst hi_eq; subst hr_eq
      by_cases hkA' : k' < A.length
      · rw [List.getElem_append_left hkA'] at heq'
        have := (hinj 0 (i + 1) (by simp) (by simp [hi]) k' r hkA' hr heq').1
        omega
      · rw [List.getElem_append_right (by omega)] at heq'
        have hsub_eq := huniq (k' - A.length) (by rw [List.length_append] at hk'; omega) i hi r hr
          (fun a b ha hb c d hc hd he => by
            have := hinj (a + 1) (b + 1) (by simp [ha]) (by simp [hb]) c d hc hd he
            exact ⟨by omega, this.2⟩)
          heq' rfl rfl
        omega

private lemma list_flatten_getLast {α : Type*} (M : List (List α)) (hM : M ≠ [])
    (hall : ∀ A ∈ M, A ≠ []) (hfl : M.flatten ≠ []) :
    M.flatten.getLast hfl = (M.getLast hM).getLast (hall _ (List.getLast_mem hM)) := by
  induction M with
  | nil => exact (hM rfl).elim
  | cons A rest ih =>
    cases rest with
    | nil => simp
    | cons B rest' =>
      have hfl' : (B :: rest').flatten ≠ [] := by
        intro h; have hB := hall B (by simp)
        simp only [List.flatten_cons, List.append_eq_nil_iff] at h; exact hB h.1
      have h1 : (A :: B :: rest').flatten.getLast hfl = (B :: rest').flatten.getLast hfl' := by
        simpa only [List.flatten_cons] using
          List.getLast_append_of_ne_nil (l := A) (l' := (B :: rest').flatten) (by simpa only [List.flatten_cons] using hfl) hfl'
      rw [h1, ih (List.cons_ne_nil B rest') (fun X hX => hall X (List.mem_cons_of_mem _ hX)) hfl']
      simp [List.getLast_cons]

private lemma list_flatten_ne_nil {α : Type*} (M : List (List α)) (hM : 0 < M.length)
    (h0 : (M[0]'hM) ≠ []) : M.flatten ≠ [] := by
  cases M with
  | nil => simp at hM
  | cons A rest =>
    simp only [List.flatten_cons, List.getElem_cons_zero, ne_eq, List.append_eq_nil_iff, not_and] at h0 ⊢
    exact fun hA => (h0 hA).elim

private lemma list_flatten_head {α : Type*} (M : List (List α)) (hM : 0 < M.length)
    (h0 : (M[0]'hM) ≠ []) (hfl : M.flatten ≠ []) :
    M.flatten.head hfl = (M[0]'hM).head h0 := by
  cases M with
  | nil => simp at hM
  | cons A rest =>
    simp only [List.flatten_cons, List.getElem_cons_zero] at h0 hfl ⊢
    exact List.head_append_of_ne_nil h0

private lemma segPts_openSeg_param_between (X₀ : Finset P2) {a b p : P2} (hab : a ≠ b)
    (r : ℕ) (hr : r + 1 < (segPts X₀ a b).length)
    (hp : p ∈ openSeg ((segPts X₀ a b)[r]'(Nat.lt_of_succ_lt hr)) ((segPts X₀ a b)[r + 1]'hr)) :
    segParam a b ((segPts X₀ a b)[r]'(Nat.lt_of_succ_lt hr)) < segParam a b p ∧
    segParam a b p < segParam a b ((segPts X₀ a b)[r + 1]'hr) := by
  obtain ⟨hlt, _, _, haff_r, haff_r1⟩ := segPts_param_lt X₀ hab r hr
  set t₀ := segParam a b ((segPts X₀ a b)[r]'(Nat.lt_of_succ_lt hr))
  set t₁ := segParam a b ((segPts X₀ a b)[r + 1]'hr)
  rcases hp with ⟨s, hs0, hs1, rfl⟩
  have hpt : ((1 - s) * ((segPts X₀ a b)[r]'(Nat.lt_of_succ_lt hr)).1 + s * ((segPts X₀ a b)[r + 1]'hr).1,
              (1 - s) * ((segPts X₀ a b)[r]'(Nat.lt_of_succ_lt hr)).2 + s * ((segPts X₀ a b)[r + 1]'hr).2) =
             ((1 - ((1 - s) * t₀ + s * t₁)) * a.1 + ((1 - s) * t₀ + s * t₁) * b.1,
              (1 - ((1 - s) * t₀ + s * t₁)) * a.2 + ((1 - s) * t₀ + s * t₁) * b.2) := by
    apply Prod.ext
    · dsimp only; rw [congrArg Prod.fst haff_r, congrArg Prod.fst haff_r1]; ring
    · dsimp only; rw [congrArg Prod.snd haff_r, congrArg Prod.snd haff_r1]; ring
  rw [hpt, segParam_of_affine hab]
  exact ⟨by nlinarith, by nlinarith⟩

set_option maxHeartbeats 1600000 in
private lemma poly_crossing_core {Q : Finset P2} {G : SimpleGraph Q} [DecidableRel G.Adj]
    (chains : ∀ e ∈ G.edgeFinset, List P2)
    (hlen : ∀ e (he : e ∈ G.edgeFinset), 2 ≤ (chains e he).length)
    (hends : ∀ e (he : e ∈ G.edgeFinset),
      ∃ u v : Q, e = s(u, v) ∧
        (chains e he).head (by have := hlen e he; intro h; simp [h] at this) = u.1 ∧
        (chains e he).getLast (by have := hlen e he; intro h; simp [h] at this) = v.1)
    (hint_notQ : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (_ : 0 < i) (hi : i + 1 < (chains e he).length),
      (chains e he)[i]'(Nat.lt_of_succ_lt hi) ∉ Q)
    (hint_inj : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (i₁ i₂ : ℕ) (_ : 0 < i₁) (hi1 : i₁ + 1 < (chains e₁ h1).length)
      (_ : 0 < i₂) (hi2 : i₂ + 1 < (chains e₂ h2).length),
      (chains e₁ h1)[i₁]'(Nat.lt_of_succ_lt hi1) = (chains e₂ h2)[i₂]'(Nat.lt_of_succ_lt hi2) → e₁ = e₂ ∧ i₁ = i₂)
    (hseg_ne : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (hi : i + 1 < (chains e he).length),
      (chains e he)[i]'(Nat.lt_of_succ_lt hi) ≠ (chains e he)[i + 1]'hi)
    (hno_vert_on_seg : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (hi : i + 1 < (chains e he).length)
      (e' : Sym2 Q) (he' : e' ∈ G.edgeFinset) (j : ℕ) (hj : j < (chains e' he').length),
      (chains e' he')[j]'hj ∉ openSeg ((chains e he)[i]'(Nat.lt_of_succ_lt hi)) ((chains e he)[i + 1]'hi))
    (hno_Q_on_seg : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (hi : i + 1 < (chains e he).length)
      (q : P2), q ∈ Q → q ∉ openSeg ((chains e he)[i]'(Nat.lt_of_succ_lt hi)) ((chains e he)[i + 1]'hi))
    (hnonpar : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (i₁ : ℕ) (hi1 : i₁ + 1 < (chains e₁ h1).length)
      (i₂ : ℕ) (hi2 : i₂ + 1 < (chains e₂ h2).length),
      (e₁ ≠ e₂ ∨ i₁ ≠ i₂) →
      (openSeg ((chains e₁ h1)[i₁]'(Nat.lt_of_succ_lt hi1)) ((chains e₁ h1)[i₁ + 1]'hi1) ∩
       openSeg ((chains e₂ h2)[i₂]'(Nat.lt_of_succ_lt hi2)) ((chains e₂ h2)[i₂ + 1]'hi2)).Nonempty →
      cross2 (sub2 ((chains e₁ h1)[i₁ + 1]'hi1) ((chains e₁ h1)[i₁]'(Nat.lt_of_succ_lt hi1)))
             (sub2 ((chains e₂ h2)[i₂ + 1]'hi2) ((chains e₂ h2)[i₂]'(Nat.lt_of_succ_lt hi2))) ≠ 0)
    (hno_triple : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset) e₃ (h3 : e₃ ∈ G.edgeFinset)
      (i₁ : ℕ) (hi1 : i₁ + 1 < (chains e₁ h1).length)
      (i₂ : ℕ) (hi2 : i₂ + 1 < (chains e₂ h2).length)
      (i₃ : ℕ) (hi3 : i₃ + 1 < (chains e₃ h3).length) (p : P2),
      p ∈ openSeg ((chains e₁ h1)[i₁]'(Nat.lt_of_succ_lt hi1)) ((chains e₁ h1)[i₁ + 1]'hi1) →
      p ∈ openSeg ((chains e₂ h2)[i₂]'(Nat.lt_of_succ_lt hi2)) ((chains e₂ h2)[i₂ + 1]'hi2) →
      p ∈ openSeg ((chains e₃ h3)[i₃]'(Nat.lt_of_succ_lt hi3)) ((chains e₃ h3)[i₃ + 1]'hi3) →
      (e₁ = e₂ ∧ i₁ = i₂) ∨ (e₁ = e₃ ∧ i₁ = i₃) ∨ (e₂ = e₃ ∧ i₂ = i₃))
    (X X₀ V_int W : Finset P2)
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hH_adj : ∀ u v : W, H.Adj u v ↔
      ∃ e, ∃ he : e ∈ G.edgeFinset, ∃ (i : ℕ) (hi : i + 1 < (chains e he).length)
        (r : ℕ) (hr : r + 1 < (segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi)) ((chains e he)[i + 1]'hi)).length),
        polyIsSubseg chains X₀ W e he i hi r hr u v)
    (hX_cover : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (i₁ : ℕ) (hi1 : i₁ + 1 < (chains e₁ h1).length)
      (i₂ : ℕ) (hi2 : i₂ + 1 < (chains e₂ h2).length) (p : P2),
      (e₁ ≠ e₂ ∨ i₁ ≠ i₂) →
      p ∈ openSeg ((chains e₁ h1)[i₁]'(Nat.lt_of_succ_lt hi1)) ((chains e₁ h1)[i₁ + 1]'hi1) →
      p ∈ openSeg ((chains e₂ h2)[i₂]'(Nat.lt_of_succ_lt hi2)) ((chains e₂ h2)[i₂ + 1]'hi2) →
      p ∈ X)
    (hX₀_le : X₀.card ≤ X.card)
    (hX₀_mem : ∀ p : P2, p ∈ X₀ ↔ p ∈ X ∧
      ∃ e₁, ∃ h1 : e₁ ∈ G.edgeFinset, ∃ e₂, ∃ h2 : e₂ ∈ G.edgeFinset,
      ∃ (i₁ : ℕ) (hi1 : i₁ + 1 < (chains e₁ h1).length) (i₂ : ℕ) (hi2 : i₂ + 1 < (chains e₂ h2).length),
        (e₁ ≠ e₂ ∨ i₁ ≠ i₂) ∧
        p ∈ openSeg ((chains e₁ h1)[i₁]'(Nat.lt_of_succ_lt hi1)) ((chains e₁ h1)[i₁ + 1]'hi1) ∧
        p ∈ openSeg ((chains e₂ h2)[i₂]'(Nat.lt_of_succ_lt hi2)) ((chains e₂ h2)[i₂ + 1]'hi2))
    (hmem_Vint : ∀ p : P2, p ∈ V_int ↔
      ∃ e, ∃ he : e ∈ G.edgeFinset, ∃ (i : ℕ) (_ : 0 < i) (hi : i + 1 < (chains e he).length),
        (chains e he)[i]'(Nat.lt_of_succ_lt hi) = p)
    (hW_mem : ∀ p : P2, p ∈ W ↔ p ∈ Q ∨ p ∈ V_int ∨ p ∈ X₀)
    (hW3 : 3 ≤ W.card) :
    (G.edgeFinset.card : ℝ) ^ 3 ≤
      64 * (Q.card : ℝ) ^ 2 * (X.card : ℝ) + 64 * (Q.card : ℝ) ^ 3 := by
  have hW_disj_QX : Disjoint Q X₀ := by
    rw [Finset.disjoint_left]
    intro p hpQ hpX
    rcases ((hX₀_mem p).mp hpX).2 with ⟨e₁, h1, _, _, i₁, hi1, _, _, _, hp1, _⟩
    exact hno_Q_on_seg e₁ h1 i₁ hi1 p hpQ hp1
  have hW_disj_VX : Disjoint V_int X₀ := by
    rw [Finset.disjoint_left]
    intro p hpV hpX
    rcases (hmem_Vint p).mp hpV with ⟨e', he', j, _, hj2, rfl⟩
    rcases ((hX₀_mem _).mp hpX).2 with ⟨e₁, h1, _, _, i₁, hi1, _, _, _, hp1, _⟩
    exact hno_vert_on_seg e₁ h1 i₁ hi1 e' he' j (by omega) hp1
  have hchain_mem_W : ∀ e (he : e ∈ G.edgeFinset) (j : ℕ) (hj : j < (chains e he).length),
      (chains e he)[j] ∈ W := by
    intro e he j hj
    by_cases hj0 : j = 0
    · subst hj0
      rcases hends e he with ⟨u, _, _, hhead, _⟩
      rw [← List.head_eq_getElem_zero (by have := hlen e he; intro h; simp [h] at this), hhead]
      exact (hW_mem _).mpr (Or.inl u.2)
    · by_cases hjl : j + 1 = (chains e he).length
      · rcases hends e he with ⟨_, v, _, _, hlast⟩
        have heq : (chains e he)[j] = (chains e he).getLast (by have := hlen e he; intro h; simp [h] at this) := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [heq, hlast]
        exact (hW_mem _).mpr (Or.inl v.2)
      · exact (hW_mem _).mpr (Or.inr (Or.inl ((hmem_Vint _).mpr ⟨e, he, j, by omega, by omega, rfl⟩)))
  let isSubseg := polyIsSubseg chains X₀ W
  have hsegPts_mem_W : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (hi : i + 1 < (chains e he).length)
      (r : ℕ) (hr : r < (segPts X₀ (chains e he)[i] (chains e he)[i + 1]).length),
      (segPts X₀ (chains e he)[i] (chains e he)[i + 1])[r] ∈ W := by
    intro e he i hi r hr
    obtain ⟨h0, h1, hmid⟩ := segPts_mem_closed X₀ (hseg_ne e he i hi) r hr
    by_cases hr0 : r = 0
    · rw [(h0 hr0).1]; exact hchain_mem_W e he i (by omega)
    · by_cases hr1 : r + 1 = (segPts X₀ (chains e he)[i] (chains e he)[i + 1]).length
      · rw [(h1 hr1).1]; exact hchain_mem_W e he (i + 1) hi
      · exact (hW_mem _).mpr (Or.inr (Or.inr (hmid (by omega) (by omega)).1))
  have hsubseg_subset : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (hi : i + 1 < (chains e he).length)
      (r : ℕ) (hr : r + 1 < (segPts X₀ (chains e he)[i] (chains e he)[i + 1]).length),
      openSeg (segPts X₀ (chains e he)[i] (chains e he)[i + 1])[r]
              (segPts X₀ (chains e he)[i] (chains e he)[i + 1])[r + 1] ⊆
        openSeg (chains e he)[i] (chains e he)[i + 1] := by
    intro e he i hi r hr
    obtain ⟨hlt, h0, h1, haff_r, haff_r1⟩ := segPts_param_lt X₀ (hseg_ne e he i hi) r hr
    have hsub := subseg_open_subset (a := (chains e he)[i]) (b := (chains e he)[i + 1]) h0 hlt h1
    rwa [← haff_r, ← haff_r1] at hsub
  have hsubseg_disj : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) i₁ (hi1 : i₁ + 1 < (chains e₁ h1).length)
      r₁ (hr1 : r₁ + 1 < (segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1]).length)
      e₂ (h2 : e₂ ∈ G.edgeFinset) i₂ (hi2 : i₂ + 1 < (chains e₂ h2).length)
      r₂ (hr2 : r₂ + 1 < (segPts X₀ (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1]).length),
      (e₁ ≠ e₂ ∨ i₁ ≠ i₂ ∨ r₁ ≠ r₂) →
      Disjoint (openSeg (segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1])[r₁]
                        (segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1])[r₁ + 1])
               (openSeg (segPts X₀ (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1])[r₂]
                        (segPts X₀ (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1])[r₂ + 1]) := by
    intro e₁ h1 i₁ hi1 r₁ hr1 e₂ h2 i₂ hi2 r₂ hr2 hne
    rw [Set.disjoint_left]
    intro p hp1 hp2
    by_cases hseg : e₁ = e₂ ∧ i₁ = i₂
    · rcases hseg with ⟨rfl, rfl⟩
      have hrne : r₁ ≠ r₂ := by rcases hne with h | h | h; exact (h rfl).elim; exact (h rfl).elim; exact h
      have hab := hseg_ne e₁ h1 i₁ hi1
      have hmono : ∀ a b : P2, a ≠ b → ∀ k₁ k₂ (hk1 : k₁ < (segPts X₀ a b).length) (hk2 : k₂ < (segPts X₀ a b).length),
          k₁ ≤ k₂ → segParam a b (segPts X₀ a b)[k₁] ≤ segParam a b (segPts X₀ a b)[k₂] := by
        intro a b hab k₁ k₂ hk1 hk2 hle
        induction hle with
        | refl => exact le_rfl
        | @step m hkm ih =>
          exact le_trans (ih (by omega)) (le_of_lt (segPts_param_lt X₀ hab m hk2).1)
      obtain ⟨ha1, hb1⟩ := segPts_openSeg_param_between X₀ hab r₁ hr1 hp1
      obtain ⟨ha2, hb2⟩ := segPts_openSeg_param_between X₀ hab r₂ hr2 hp2
      rcases lt_or_gt_of_ne hrne with hlt | hgt
      · have := hmono _ _ hab (r₁ + 1) r₂ hr1 (by omega) (by omega); linarith
      · have := hmono _ _ hab (r₂ + 1) r₁ hr2 (by omega) (by omega); linarith
    · have hne12 : e₁ ≠ e₂ ∨ i₁ ≠ i₂ := by
        by_contra h; push Not at h; exact hseg h
      have hp_o1 := hsubseg_subset e₁ h1 i₁ hi1 r₁ hr1 hp1
      have hp_o2 := hsubseg_subset e₂ h2 i₂ hi2 r₂ hr2 hp2
      have hpX : p ∈ X₀ := (hX₀_mem p).mpr ⟨hX_cover e₁ h1 e₂ h2 i₁ hi1 i₂ hi2 p hne12 hp_o1 hp_o2,
        ⟨e₁, h1, e₂, h2, i₁, hi1, i₂, hi2, hne12, hp_o1, hp_o2⟩⟩
      exact segPts_no_X0 X₀ (hseg_ne e₁ h1 i₁ hi1) r₁ hr1 hpX hp1
  have hSP : StraightPlanar W H := by
    refine ⟨?_, ?_⟩
    · intro u v w hadj hw_open
      rcases (hH_adj u v).mp hadj with ⟨e, he, i, hi, r, hr, hsub⟩
      unfold polyIsSubseg at hsub
      have hopen_eq : openSeg u.1 v.1 =
          openSeg (segPts X₀ (chains e he)[i] (chains e he)[i + 1])[r]
                  (segPts X₀ (chains e he)[i] (chains e he)[i + 1])[r + 1] := by
        rw [Sym2.eq_iff] at hsub
        rcases hsub with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, openSeg_symm]
      rw [hopen_eq] at hw_open
      have hw_parent := hsubseg_subset e he i hi r hr hw_open
      rcases (hW_mem w.1).mp w.2 with hQ | hV | hX
      · exact hno_Q_on_seg e he i hi w.1 hQ hw_parent
      · rcases (hmem_Vint w.1).mp hV with ⟨e', he', j, _, hj2, hj_eq⟩
        exact hno_vert_on_seg e he i hi e' he' j (by omega) (hj_eq.symm ▸ hw_parent)
      · exact segPts_no_X0 X₀ (hseg_ne e he i hi) r hr hX hw_open
    · intro u₁ v₁ u₂ v₂ hadj1 hadj2 hne_e
      rcases (hH_adj u₁ v₁).mp hadj1 with ⟨e₁, h1, i₁, hi1, r₁, hr1, hs1⟩
      rcases (hH_adj u₂ v₂).mp hadj2 with ⟨e₂, h2, i₂, hi2, r₂, hr2, hs2⟩
      have hopen1 : openSeg u₁.1 v₁.1 =
          openSeg (segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1])[r₁]
                  (segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1])[r₁ + 1] := by
        unfold polyIsSubseg at hs1; rw [Sym2.eq_iff] at hs1
        rcases hs1 with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b]
        · rw [a, b, openSeg_symm]
      have hopen2 : openSeg u₂.1 v₂.1 =
          openSeg (segPts X₀ (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1])[r₂]
                  (segPts X₀ (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1])[r₂ + 1] := by
        unfold polyIsSubseg at hs2; rw [Sym2.eq_iff] at hs2
        rcases hs2 with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b]
        · rw [a, b, openSeg_symm]
      rw [hopen1, hopen2]
      apply hsubseg_disj e₁ h1 i₁ hi1 r₁ hr1 e₂ h2 i₂ hi2 r₂ hr2
      by_contra hsame; push Not at hsame
      rcases hsame with ⟨rfl, rfl, rfl⟩
      apply hne_e
      have hval_eq : s(u₁.1, v₁.1) = s(u₂.1, v₂.1) := hs1.trans hs2.symm
      rw [Sym2.eq_iff] at hval_eq ⊢
      rcases hval_eq with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨Subtype.ext a, Subtype.ext b⟩
      · exact Or.inr ⟨Subtype.ext a, Subtype.ext b⟩
  obtain ⟨R, hR_src, hR_α, hR_planar, hR_deg4⟩ := rotSys_of_straightPlanar hSP hW3
  let emb : Q → W := fun q => ⟨q.1, (hW_mem q.1).mpr (Or.inl q.2)⟩
  have hemb_inj : Function.Injective emb := fun a b h => Subtype.ext (congrArg (fun w : W => w.1) h)
  have hsubseg_uniq : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) i₁ (hi1 : i₁ + 1 < (chains e₁ h1).length)
      r₁ (hr1 : r₁ + 1 < (segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1]).length)
      e₂ (h2 : e₂ ∈ G.edgeFinset) i₂ (hi2 : i₂ + 1 < (chains e₂ h2).length)
      r₂ (hr2 : r₂ + 1 < (segPts X₀ (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1]).length) (u v : W),
      isSubseg e₁ h1 i₁ hi1 r₁ hr1 u v → isSubseg e₂ h2 i₂ hi2 r₂ hr2 u v →
      e₁ = e₂ ∧ i₁ = i₂ ∧ r₁ = r₂ := by
    intro e₁ h1 i₁ hi1 r₁ hr1 e₂ h2 i₂ hi2 r₂ hr2 u v hs1 hs2
    by_contra hne
    have hdisj := hsubseg_disj e₁ h1 i₁ hi1 r₁ hr1 e₂ h2 i₂ hi2 r₂ hr2 (by by_contra h; push Not at h; exact hne h)
    have hmid : (((1 - (1 / 2 : ℝ)) * u.1.1 + (1 / 2 : ℝ) * v.1.1),
                 ((1 - (1 / 2 : ℝ)) * u.1.2 + (1 / 2 : ℝ) * v.1.2)) ∈ openSeg u.1 v.1 :=
      ⟨1 / 2, by norm_num, by norm_num, rfl⟩
    have ho1 : openSeg u.1 v.1 =
        openSeg (segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1])[r₁]
                (segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1])[r₁ + 1] := by
      unfold isSubseg polyIsSubseg at hs1; rw [Sym2.eq_iff] at hs1
      rcases hs1 with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b]
      · rw [a, b, openSeg_symm]
    have ho2 : openSeg u.1 v.1 =
        openSeg (segPts X₀ (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1])[r₂]
                (segPts X₀ (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1])[r₂ + 1] := by
      unfold isSubseg polyIsSubseg at hs2; rw [Sym2.eq_iff] at hs2
      rcases hs2 with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b]
      · rw [a, b, openSeg_symm]
    exact Set.disjoint_left.mp hdisj (ho1 ▸ hmid) (ho2 ▸ hmid)
  have hdeg_Vint := poly_deg_Vint chains hlen hends hint_notQ hint_inj hseg_ne X₀ W H hH_adj
    hchain_mem_W hsegPts_mem_W hsubseg_uniq R hR_src
    (fun e he i h1 h2 => Finset.disjoint_left.mp hW_disj_VX ((hmem_Vint _).mpr ⟨e, he, i, h1, h2, rfl⟩))
  have hdeg_X0 := poly_deg_X0 chains hseg_ne hno_vert_on_seg hnonpar hno_triple X₀ W H hH_adj
    (fun p hp => ((hX₀_mem p).mp hp).2) hsegPts_mem_W R hR_src hR_deg4
  let segDarts : ∀ (e : Sym2 Q) (he : e ∈ G.edgeFinset) (i : ℕ) (hi : i + 1 < (chains e he).length),
      List {p : W × W // H.Adj p.1 p.2} := fun e he i hi =>
    (List.range ((segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi)) ((chains e he)[i + 1]'hi)).length - 1)).pmap
      (fun r (hr : r + 1 < (segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi)) ((chains e he)[i + 1]'hi)).length) =>
        let u : W := ⟨(segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi)) ((chains e he)[i + 1]'hi))[r]'(Nat.lt_of_succ_lt hr),
          hsegPts_mem_W e he i hi r (Nat.lt_of_succ_lt hr)⟩
        let v : W := ⟨(segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi)) ((chains e he)[i + 1]'hi))[r + 1]'hr,
          hsegPts_mem_W e he i hi (r + 1) hr⟩
        ⟨(u, v), (hH_adj u v).mpr ⟨e, he, i, hi, r, hr, rfl⟩⟩)
      (fun r hr => by rw [List.mem_range] at hr; omega)
  let trail : ∀ e ∈ G.edgeFinset, List {p : W × W // H.Adj p.1 p.2} := fun e he =>
    ((List.range ((chains e he).length - 1)).pmap
      (fun i (hi : i + 1 < (chains e he).length) => segDarts e he i hi)
      (fun i hi => by rw [List.mem_range] at hi; omega)).flatten
  have hsegDarts_ne : ∀ e (he : e ∈ G.edgeFinset) i (hi : i + 1 < (chains e he).length),
      segDarts e he i hi ≠ [] := by
    intro e he i hi
    have hl := segPts_len X₀ (chains e he)[i] (chains e he)[i + 1]
    intro h; have := congrArg List.length h
    simp only [segDarts, List.length_pmap, List.length_range, List.length_nil] at this; omega
  have hsegDarts_head : ∀ e (he : e ∈ G.edgeFinset) i (hi : i + 1 < (chains e he).length),
      ((segDarts e he i hi).head (hsegDarts_ne e he i hi)).1.1.1 = (chains e he)[i] := by
    intro e he i hi
    have hl := segPts_len X₀ (chains e he)[i] (chains e he)[i + 1]
    rw [List.head_eq_getElem_zero]
    simp only [segDarts, List.getElem_pmap, List.getElem_range]
    exact ((segPts_mem_closed X₀ (hseg_ne e he i hi) 0 (by omega)).1 rfl).1
  have hsegDarts_last : ∀ e (he : e ∈ G.edgeFinset) i (hi : i + 1 < (chains e he).length),
      ((segDarts e he i hi).getLast (hsegDarts_ne e he i hi)).1.2.1 = (chains e he)[i + 1] := by
    intro e he i hi
    have hl := segPts_len X₀ (chains e he)[i] (chains e he)[i + 1]
    rw [List.getLast_eq_getElem]
    simp only [segDarts, List.getElem_pmap, List.length_pmap, List.length_range, List.getElem_range]
    have hidx : (segPts X₀ (chains e he)[i] (chains e he)[i + 1]).length - 1 - 1 + 1 =
        (segPts X₀ (chains e he)[i] (chains e he)[i + 1]).length - 1 := by omega
    simp only [hidx]
    exact ((segPts_mem_closed X₀ (hseg_ne e he i hi) _ (by omega)).2.1 (by omega)).1
  have hrep : IsCrossingRep G.edgeFinset R emb trail := by
    refine ⟨hR_planar, hemb_inj, ?_, ?_⟩
    · intro e he
      rcases hends e he with ⟨u, v, he_uv, hhead_c, hlast_c⟩
      refine ⟨u, v, he_uv, ?_⟩
      set Ls := (List.range ((chains e he).length - 1)).pmap
        (fun i (hi : i + 1 < (chains e he).length) => segDarts e he i hi)
        (fun i hi => by rw [List.mem_range] at hi; omega)
      have hLs_len : Ls.length = (chains e he).length - 1 := by simp [Ls]
      have hLs_pos : 0 < Ls.length := by have := hlen e he; omega
      have hLs_ne_all : ∀ L ∈ Ls, L ≠ [] := by
        intro L hL
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hL
        simp only [Ls, List.getElem_pmap, List.getElem_range]
        exact hsegDarts_ne e he i (by rw [hLs_len] at hi; omega)
      have hne_tr : trail e he ≠ [] :=
        list_flatten_ne_nil Ls hLs_pos (hLs_ne_all (Ls[0]'hLs_pos) (List.getElem_mem _))
      refine ⟨hne_tr, ?_, ?_, ?_⟩
      · rw [hR_src]; apply Subtype.ext
        have hhd : (trail e he).head hne_tr = (Ls[0]'hLs_pos).head (hLs_ne_all _ (List.getElem_mem _)) :=
          list_flatten_head Ls hLs_pos (hLs_ne_all _ (List.getElem_mem _)) hne_tr
        have hhd_eq : (Ls[0]'hLs_pos).head (hLs_ne_all _ (List.getElem_mem _)) =
            (segDarts e he 0 (by have := hlen e he; omega)).head (hsegDarts_ne e he 0 (by have := hlen e he; omega)) := by
          simp only [Ls, List.getElem_pmap, List.getElem_range]
        rw [hhd, hhd_eq, hsegDarts_head]
        rw [← List.head_eq_getElem_zero (by have := hlen e he; intro h; simp [h] at this)]
        exact hhead_c
      · rw [hR_src, hR_α]; dsimp only; apply Subtype.ext
        have hgl : (trail e he).getLast hne_tr =
            (Ls[Ls.length - 1]'(by omega)).getLast (hLs_ne_all _ (List.getElem_mem _)) := by
          rw [list_flatten_getLast Ls (by intro h; rw [h] at hLs_pos; simp at hLs_pos) hLs_ne_all hne_tr]
          congr 1; exact List.getLast_eq_getElem _
        have hgl_eq : (Ls[Ls.length - 1]'(by omega)).getLast (hLs_ne_all _ (List.getElem_mem _)) =
            (segDarts e he ((chains e he).length - 2) (by have := hlen e he; omega)).getLast
              (hsegDarts_ne e he ((chains e he).length - 2) (by have := hlen e he; omega)) := by
          have h1 : Ls.length - 1 = (chains e he).length - 2 := by omega
          simp only [h1, Ls, List.getElem_pmap, List.getElem_range]
        rw [hgl, hgl_eq, hsegDarts_last]
        have heq_last : (chains e he)[(chains e he).length - 2 + 1]'(by have := hlen e he; omega) =
            (chains e he).getLast (by have := hlen e he; intro h; simp [h] at this) := by
          rw [List.getLast_eq_getElem]; congr 1; have := hlen e he; omega
        rw [heq_last]; exact hlast_c
      · intro k hk
        have hk' : k + 1 < Ls.flatten.length := hk
        rcases list_flatten_adj Ls k hk' hLs_ne_all with ⟨i, hi, r, hr, hget1, hget2⟩ | ⟨i, hi, hget1, hget2⟩
        · have hi_lt : i + 1 < (chains e he).length := by rw [hLs_len] at hi; omega
          have hLsi : Ls[i] = segDarts e he i hi_lt := by simp [Ls]
          have hr_lt : r + 1 + 1 < (segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi_lt)) ((chains e he)[i + 1]'hi_lt)).length := by
            rw [hLsi] at hr; simp only [segDarts, List.length_pmap, List.length_range] at hr; omega
          have hd1 : (trail e he)[k]'(Nat.lt_of_succ_lt hk) =
              ⟨(⟨(segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi_lt)) ((chains e he)[i + 1]'hi_lt))[r]'(by omega), hsegPts_mem_W e he i hi_lt r (by omega)⟩,
                ⟨(segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi_lt)) ((chains e he)[i + 1]'hi_lt))[r + 1]'(by omega), hsegPts_mem_W e he i hi_lt (r + 1) (by omega)⟩),
               (hH_adj _ _).mpr ⟨e, he, i, hi_lt, r, by omega, rfl⟩⟩ := by
            change Ls.flatten[k]'(Nat.lt_of_succ_lt hk') = _; rw [hget1]; simp only [Ls, segDarts, List.getElem_pmap, List.getElem_range]
          have hd2 : (trail e he)[k + 1]'hk =
              ⟨(⟨(segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi_lt)) ((chains e he)[i + 1]'hi_lt))[r + 1]'(by omega), hsegPts_mem_W e he i hi_lt (r + 1) (by omega)⟩,
                ⟨(segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi_lt)) ((chains e he)[i + 1]'hi_lt))[r + 2]'hr_lt, hsegPts_mem_W e he i hi_lt (r + 2) hr_lt⟩),
               (hH_adj _ _).mpr ⟨e, he, i, hi_lt, r + 1, hr_lt, rfl⟩⟩ := by
            change Ls.flatten[k + 1]'hk' = _; rw [hget2]; simp only [Ls, segDarts, List.getElem_pmap, List.getElem_range]
          have hα1 : R.α ((trail e he)[k]'(Nat.lt_of_succ_lt hk)) =
              ⟨(⟨(segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi_lt)) ((chains e he)[i + 1]'hi_lt))[r + 1]'(by omega), hsegPts_mem_W e he i hi_lt (r + 1) (by omega)⟩,
                ⟨(segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi_lt)) ((chains e he)[i + 1]'hi_lt))[r]'(by omega), hsegPts_mem_W e he i hi_lt r (by omega)⟩),
               (hH_adj _ _).mpr ⟨e, he, i, hi_lt, r, by omega, by unfold polyIsSubseg; rw [Sym2.eq_swap]⟩⟩ := by
            rw [hR_α, hd1]
          have ⟨hdeg4, hσ2⟩ := hdeg_X0 e he i hi_lt (r + 1) (by omega) hr_lt
            ⟨(segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi_lt)) ((chains e he)[i + 1]'hi_lt))[r + 1]'(by omega), hsegPts_mem_W e he i hi_lt (r + 1) (by omega)⟩
            ⟨(segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi_lt)) ((chains e he)[i + 1]'hi_lt))[r]'(by omega), hsegPts_mem_W e he i hi_lt r (by omega)⟩
            ⟨(segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi_lt)) ((chains e he)[i + 1]'hi_lt))[r + 2]'hr_lt, hsegPts_mem_W e he i hi_lt (r + 2) hr_lt⟩
            rfl rfl rfl
            ((hH_adj _ _).mpr ⟨e, he, i, hi_lt, r, by omega, by unfold polyIsSubseg; rw [Sym2.eq_swap]⟩)
            ((hH_adj _ _).mpr ⟨e, he, i, hi_lt, r + 1, hr_lt, rfl⟩)
          have hw_notQ : (R.src (R.α ((trail e he)[k]'(Nat.lt_of_succ_lt hk)))).1 ∈ X₀ := by
            rw [hR_src, hα1]
            exact ((segPts_mem_closed X₀ (hseg_ne e he i hi_lt) (r + 1) (by omega)).2.2 (by omega) hr_lt).1
          refine ⟨fun ⟨q, hq⟩ => Finset.disjoint_left.mp hW_disj_QX q.2 (congrArg Subtype.val hq ▸ hw_notQ),
            by rw [hR_src, hR_src, hα1, hd2], Or.inr ?_⟩
          have hsrc_eq : R.src (R.α ((trail e he)[k]'(Nat.lt_of_succ_lt hk))) =
              ⟨(segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi_lt)) ((chains e he)[i + 1]'hi_lt))[r + 1]'(by omega), hsegPts_mem_W e he i hi_lt (r + 1) (by omega)⟩ := by
            rw [hR_src, hα1]
          rw [hsrc_eq]
          refine ⟨hdeg4, ?_⟩
          rw [hd2, hα1]
          exact hσ2.symm
        · have hi_lt : i + 1 + 1 < (chains e he).length := by rw [hLs_len] at hi; omega
          have hi0_lt : i + 1 < (chains e he).length := by omega
          have hdeg2 := hdeg_Vint e he (i + 1) (by omega) hi_lt
          set w : W := ⟨(chains e he)[i + 1]'(Nat.lt_of_succ_lt hi_lt), hchain_mem_W e he (i + 1) (Nat.lt_of_succ_lt hi_lt)⟩
          have hsrc_α : R.src (R.α ((trail e he)[k]'(Nat.lt_of_succ_lt hk))) = w := by
            rw [hR_src, hR_α]; dsimp only; apply Subtype.ext
            change (Ls.flatten[k]'(Nat.lt_of_succ_lt hk')).1.2.1 = (chains e he)[i + 1]'(Nat.lt_of_succ_lt hi_lt)
            rw [hget1]
            have hgl : (Ls[i]'(Nat.lt_of_succ_lt hi)).getLast (hLs_ne_all _ (List.getElem_mem _)) =
                (segDarts e he i hi0_lt).getLast (hsegDarts_ne e he i hi0_lt) := by
              simp only [Ls, List.getElem_pmap, List.getElem_range]
            rw [hgl]; exact hsegDarts_last e he i hi0_lt
          have hsrc_nxt : R.src ((trail e he)[k + 1]'hk) = w := by
            rw [hR_src]; apply Subtype.ext
            change (Ls.flatten[k + 1]'hk').1.1.1 = (chains e he)[i + 1]'(Nat.lt_of_succ_lt hi_lt)
            rw [hget2]
            have hhd : (Ls[i + 1]'hi).head (hLs_ne_all _ (List.getElem_mem _)) =
                (segDarts e he (i + 1) hi_lt).head (hsegDarts_ne e he (i + 1) hi_lt) := by
              simp only [Ls, List.getElem_pmap, List.getElem_range]
            rw [hhd]; exact hsegDarts_head e he (i + 1) hi_lt
          refine ⟨fun ⟨q, hq⟩ => hint_notQ e he (i + 1) (by omega) hi_lt (by
              have h := congrArg Subtype.val (hq.trans hsrc_α)
              dsimp only [emb, w] at h; rw [← h]; exact q.2),
            hsrc_nxt.trans hsrc_α.symm, Or.inl ?_⟩
          rw [hsrc_α]
          refine ⟨hdeg2, ?_⟩
          have ⟨hpair_w, _, _⟩ := rotSys_deg2_invol R hdeg2 hsrc_α
          have hmem2 : (trail e he)[k + 1]'hk ∈ ({R.α ((trail e he)[k]'(Nat.lt_of_succ_lt hk)), R.σ (R.α ((trail e he)[k]'(Nat.lt_of_succ_lt hk)))} : Finset _) := by
            rw [hpair_w]; simp [hsrc_nxt]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
          rcases hmem2 with hsame_d | hgood
          · exfalso
            have hl1 := segPts_len X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi0_lt)) ((chains e he)[i + 1]'hi0_lt)
            have hl2 := segPts_len X₀ ((chains e he)[i + 1]'(Nat.lt_of_succ_lt hi_lt)) ((chains e he)[i + 1 + 1]'hi_lt)
            have hd1_sub : isSubseg e he i hi0_lt ((segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi0_lt)) ((chains e he)[i + 1]'hi0_lt)).length - 2)
                (by omega)
                (R.α ((trail e he)[k]'(Nat.lt_of_succ_lt hk))).1.1 (R.α ((trail e he)[k]'(Nat.lt_of_succ_lt hk))).1.2 := by
              rw [hR_α]; unfold isSubseg polyIsSubseg; rw [Sym2.eq_swap]
              change s((Ls.flatten[k]'(Nat.lt_of_succ_lt hk')).1.1.1, (Ls.flatten[k]'(Nat.lt_of_succ_lt hk')).1.2.1) = _
              rw [hget1]
              have hgl : (Ls[i]'(Nat.lt_of_succ_lt hi)).getLast (hLs_ne_all _ (List.getElem_mem _)) =
                  (segDarts e he i hi0_lt).getLast (hsegDarts_ne e he i hi0_lt) := by
                simp only [Ls, List.getElem_pmap, List.getElem_range]
              rw [hgl, List.getLast_eq_getElem]
              simp only [segDarts, List.getElem_pmap, List.length_pmap, List.length_range, List.getElem_range]
              have hsub2 : (segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi0_lt)) ((chains e he)[i + 1]'hi0_lt)).length - 1 - 1 =
                  (segPts X₀ ((chains e he)[i]'(Nat.lt_of_succ_lt hi0_lt)) ((chains e he)[i + 1]'hi0_lt)).length - 2 := by omega
              simp only [hsub2]
            have hd2_sub : isSubseg e he (i + 1) hi_lt 0 (by omega)
                ((trail e he)[k + 1]'hk).1.1 ((trail e he)[k + 1]'hk).1.2 := by
              change s((Ls.flatten[k + 1]'hk').1.1.1, (Ls.flatten[k + 1]'hk').1.2.1) = _
              rw [hget2]
              have hhd : (Ls[i + 1]'hi).head (hLs_ne_all _ (List.getElem_mem _)) =
                  (segDarts e he (i + 1) hi_lt).head (hsegDarts_ne e he (i + 1) hi_lt) := by
                simp only [Ls, List.getElem_pmap, List.getElem_range]
              rw [hhd, List.head_eq_getElem_zero]
              simp only [segDarts, List.getElem_pmap, List.getElem_range]
            rw [hsame_d] at hd2_sub
            have := hsubseg_uniq e he i hi0_lt _ (by omega) e he (i + 1) hi_lt 0 (by omega) _ _ hd1_sub hd2_sub
            omega
          · exact hgood
    · intro e₁ h1 e₂ h2 k₁ k₂ hpair_eq
      set Ls₁ := (List.range ((chains e₁ h1).length - 1)).pmap
        (fun i (hi : i + 1 < (chains e₁ h1).length) => segDarts e₁ h1 i hi)
        (fun i hi => by rw [List.mem_range] at hi; omega)
      set Ls₂ := (List.range ((chains e₂ h2).length - 1)).pmap
        (fun i (hi : i + 1 < (chains e₂ h2).length) => segDarts e₂ h2 i hi)
        (fun i hi => by rw [List.mem_range] at hi; omega)
      have hk1 : k₁.1 < Ls₁.flatten.length := k₁.2
      have hk2 : k₂.1 < Ls₂.flatten.length := k₂.2
      obtain ⟨i₁, hi1, r₁, hr1, hget1, huniq1⟩ := list_flatten_get Ls₁ k₁.1 hk1
      obtain ⟨i₂, hi2, r₂, hr2, hget2, _⟩ := list_flatten_get Ls₂ k₂.1 hk2
      have hi1' : i₁ + 1 < (chains e₁ h1).length := by simp only [Ls₁, List.length_pmap, List.length_range] at hi1; omega
      have hi2' : i₂ + 1 < (chains e₂ h2).length := by simp only [Ls₂, List.length_pmap, List.length_range] at hi2; omega
      have hLs1i : Ls₁[i₁]'hi1 = segDarts e₁ h1 i₁ hi1' := by simp [Ls₁]
      have hLs2i : Ls₂[i₂]'hi2 = segDarts e₂ h2 i₂ hi2' := by simp [Ls₂]
      have hr1' : r₁ + 1 < (segPts X₀ ((chains e₁ h1)[i₁]'(Nat.lt_of_succ_lt hi1')) ((chains e₁ h1)[i₁ + 1]'hi1')).length := by
        rw [hLs1i] at hr1; simp only [segDarts, List.length_pmap, List.length_range] at hr1; omega
      have hr2' : r₂ + 1 < (segPts X₀ ((chains e₂ h2)[i₂]'(Nat.lt_of_succ_lt hi2')) ((chains e₂ h2)[i₂ + 1]'hi2')).length := by
        rw [hLs2i] at hr2; simp only [segDarts, List.length_pmap, List.length_range] at hr2; omega
      have hsub1 : isSubseg e₁ h1 i₁ hi1' r₁ hr1' ((trail e₁ h1)[k₁.1]'k₁.2).1.1 ((trail e₁ h1)[k₁.1]'k₁.2).1.2 := by
        change s((Ls₁.flatten[k₁.1]'hk1).1.1.1, (Ls₁.flatten[k₁.1]'hk1).1.2.1) = _
        rw [hget1]; simp only [Ls₁, segDarts, List.getElem_pmap, List.getElem_range]
      have hsub2 : isSubseg e₂ h2 i₂ hi2' r₂ hr2' ((trail e₂ h2)[k₂.1]'k₂.2).1.1 ((trail e₂ h2)[k₂.1]'k₂.2).1.2 := by
        change s((Ls₂.flatten[k₂.1]'hk2).1.1.1, (Ls₂.flatten[k₂.1]'hk2).1.2.1) = _
        rw [hget2]; simp only [Ls₂, segDarts, List.getElem_pmap, List.getElem_range]
      have hsame_uv : s(((trail e₁ h1)[k₁.1]'k₁.2).1.1, ((trail e₁ h1)[k₁.1]'k₁.2).1.2) =
          s(((trail e₂ h2)[k₂.1]'k₂.2).1.1, ((trail e₂ h2)[k₂.1]'k₂.2).1.2) := by
        rw [Sym2.eq_iff] at hpair_eq ⊢
        rcases hpair_eq with ⟨ha, _⟩ | ⟨ha, _⟩
        · exact Or.inl ⟨congrArg (fun d => d.1.1) ha, congrArg (fun d => d.1.2) ha⟩
        · rw [hR_α] at ha
          exact Or.inr ⟨congrArg (fun d => d.1.1) ha, congrArg (fun d => d.1.2) ha⟩
      have hsub2' : isSubseg e₂ h2 i₂ hi2' r₂ hr2' ((trail e₁ h1)[k₁.1]'k₁.2).1.1 ((trail e₁ h1)[k₁.1]'k₁.2).1.2 := by
        unfold isSubseg polyIsSubseg at hsub2 ⊢
        rw [← hsub2]
        rw [Sym2.eq_iff] at hsame_uv ⊢
        rcases hsame_uv with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨congrArg Subtype.val a, congrArg Subtype.val b⟩
        · exact Or.inr ⟨congrArg Subtype.val a, congrArg Subtype.val b⟩
      obtain ⟨rfl, rfl, rfl⟩ := hsubseg_uniq e₁ h1 i₁ hi1' r₁ hr1' e₂ h2 i₂ hi2' r₂ hr2' _ _ hsub1 hsub2'
      refine ⟨rfl, ?_⟩
      apply huniq1 k₂.1 hk2 i₁ hi1 r₁ hr1 _ hget2 rfl rfl
      intro a b ha hb c d hc hd heq_d
      have ha' : a + 1 < (chains e₁ h1).length := by simp only [Ls₁, List.length_pmap, List.length_range] at ha; omega
      have hb' : b + 1 < (chains e₁ h1).length := by simp only [Ls₁, List.length_pmap, List.length_range] at hb; omega
      have hLa : Ls₁[a]'ha = segDarts e₁ h1 a ha' := by simp [Ls₁]
      have hLb : Ls₁[b]'hb = segDarts e₁ h1 b hb' := by simp [Ls₁]
      have hc' : c + 1 < (segPts X₀ ((chains e₁ h1)[a]'(Nat.lt_of_succ_lt ha')) ((chains e₁ h1)[a + 1]'ha')).length := by
        rw [hLa] at hc; simp only [segDarts, List.length_pmap, List.length_range] at hc; omega
      have hd' : d + 1 < (segPts X₀ ((chains e₁ h1)[b]'(Nat.lt_of_succ_lt hb')) ((chains e₁ h1)[b + 1]'hb')).length := by
        rw [hLb] at hd; simp only [segDarts, List.length_pmap, List.length_range] at hd; omega
      have hsa : isSubseg e₁ h1 a ha' c hc' ((Ls₁[a]'ha)[c]'hc).1.1 ((Ls₁[a]'ha)[c]'hc).1.2 := by
        simp only [Ls₁, segDarts, List.getElem_pmap, List.getElem_range]; rfl
      have hsb : isSubseg e₁ h1 b hb' d hd' ((Ls₁[a]'ha)[c]'hc).1.1 ((Ls₁[a]'ha)[c]'hc).1.2 := by
        rw [heq_d]; simp only [Ls₁, segDarts, List.getElem_pmap, List.getElem_range]; rfl
      have ⟨_, hab_eq, hcd_eq⟩ := hsubseg_uniq e₁ h1 a ha' c hc' e₁ h1 b hb' d hd' _ _ hsa hsb
      exact ⟨hab_eq, hcd_eq⟩
  have hdeg4_le : (deg4NonReal R emb).card ≤ X₀.card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro w hw
    simp only [Finset.mem_coe, deg4NonReal, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, not_exists] at hw
    rcases (hW_mem w.1).mp w.2 with hQ | hV | hX
    · exact absurd (Subtype.ext rfl) (hw.1 ⟨w.1, hQ⟩)
    · rcases (hmem_Vint w.1).mp hV with ⟨e, he, i, h1, h2, hweq⟩
      have hdeg2 := hdeg_Vint e he i h1 h2
      have hw_eq : (⟨(chains e he)[i], hchain_mem_W e he i (by omega)⟩ : W) = w := Subtype.ext hweq
      rw [hw_eq] at hdeg2; omega
    · exact Finset.mem_coe.mpr hX
  have hcr := crossingRotSys_crossing_lemma G R emb trail hrep
  rw [Fintype.card_coe] at hcr
  have hcard_r : ((deg4NonReal R emb).card : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast (hdeg4_le.trans hX₀_le)
  have hnn : 0 ≤ 64 * (Q.card : ℝ) ^ 2 := by positivity
  nlinarith

/-- **Polygonal-Arrangement Crossing Lemma:**
Given a simple graph `G` on `Q ⊂ ℝ²` whose edges are realized by polygonal chains with pairwise
distinct internal vertices (disjoint from `Q`), no chain vertex on any open segment, all pairwise
segment intersections transverse (non-parallel), no triple segment intersections, and all pairwise
interior intersections covered by a finite set `X`, we have
`|E(G)|³ ≤ 64 |Q|² |X| + 64 |Q|³`. -/
theorem polygonal_arrangement_crossing_lemma (Q : Finset P2) (G : SimpleGraph Q) [DecidableRel G.Adj]
    (chains : ∀ e ∈ G.edgeFinset, List P2)
    (hlen : ∀ e (he : e ∈ G.edgeFinset), 2 ≤ (chains e he).length)
    (hends : ∀ e (he : e ∈ G.edgeFinset),
      ∃ u v : Q, e = s(u, v) ∧
        (chains e he).head (by have := hlen e he; intro h; simp [h] at this) = u.1 ∧
        (chains e he).getLast (by have := hlen e he; intro h; simp [h] at this) = v.1)
    (hint_notQ : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (_ : 0 < i) (hi : i + 1 < (chains e he).length),
      (chains e he)[i]'(Nat.lt_of_succ_lt hi) ∉ Q)
    (hint_inj : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (i₁ i₂ : ℕ) (_ : 0 < i₁) (hi1 : i₁ + 1 < (chains e₁ h1).length)
      (_ : 0 < i₂) (hi2 : i₂ + 1 < (chains e₂ h2).length),
      (chains e₁ h1)[i₁]'(Nat.lt_of_succ_lt hi1) = (chains e₂ h2)[i₂]'(Nat.lt_of_succ_lt hi2) → e₁ = e₂ ∧ i₁ = i₂)
    (hseg_ne : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (hi : i + 1 < (chains e he).length),
      (chains e he)[i]'(Nat.lt_of_succ_lt hi) ≠ (chains e he)[i + 1]'hi)
    (hno_vert_on_seg : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (hi : i + 1 < (chains e he).length)
      (e' : Sym2 Q) (he' : e' ∈ G.edgeFinset) (j : ℕ) (hj : j < (chains e' he').length),
      (chains e' he')[j]'hj ∉ openSeg ((chains e he)[i]'(Nat.lt_of_succ_lt hi)) ((chains e he)[i + 1]'hi))
    (hno_Q_on_seg : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (hi : i + 1 < (chains e he).length)
      (q : P2), q ∈ Q → q ∉ openSeg ((chains e he)[i]'(Nat.lt_of_succ_lt hi)) ((chains e he)[i + 1]'hi))
    (hnonpar : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (i₁ : ℕ) (hi1 : i₁ + 1 < (chains e₁ h1).length)
      (i₂ : ℕ) (hi2 : i₂ + 1 < (chains e₂ h2).length),
      (e₁ ≠ e₂ ∨ i₁ ≠ i₂) →
      (openSeg ((chains e₁ h1)[i₁]'(Nat.lt_of_succ_lt hi1)) ((chains e₁ h1)[i₁ + 1]'hi1) ∩
       openSeg ((chains e₂ h2)[i₂]'(Nat.lt_of_succ_lt hi2)) ((chains e₂ h2)[i₂ + 1]'hi2)).Nonempty →
      cross2 (sub2 ((chains e₁ h1)[i₁ + 1]'hi1) ((chains e₁ h1)[i₁]'(Nat.lt_of_succ_lt hi1)))
             (sub2 ((chains e₂ h2)[i₂ + 1]'hi2) ((chains e₂ h2)[i₂]'(Nat.lt_of_succ_lt hi2))) ≠ 0)
    (hno_triple : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset) e₃ (h3 : e₃ ∈ G.edgeFinset)
      (i₁ : ℕ) (hi1 : i₁ + 1 < (chains e₁ h1).length)
      (i₂ : ℕ) (hi2 : i₂ + 1 < (chains e₂ h2).length)
      (i₃ : ℕ) (hi3 : i₃ + 1 < (chains e₃ h3).length) (p : P2),
      p ∈ openSeg ((chains e₁ h1)[i₁]'(Nat.lt_of_succ_lt hi1)) ((chains e₁ h1)[i₁ + 1]'hi1) →
      p ∈ openSeg ((chains e₂ h2)[i₂]'(Nat.lt_of_succ_lt hi2)) ((chains e₂ h2)[i₂ + 1]'hi2) →
      p ∈ openSeg ((chains e₃ h3)[i₃]'(Nat.lt_of_succ_lt hi3)) ((chains e₃ h3)[i₃ + 1]'hi3) →
      (e₁ = e₂ ∧ i₁ = i₂) ∨ (e₁ = e₃ ∧ i₁ = i₃) ∨ (e₂ = e₃ ∧ i₂ = i₃))
    (X : Finset P2)
    (hX_cover : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (i₁ : ℕ) (hi1 : i₁ + 1 < (chains e₁ h1).length)
      (i₂ : ℕ) (hi2 : i₂ + 1 < (chains e₂ h2).length) (p : P2),
      (e₁ ≠ e₂ ∨ i₁ ≠ i₂) →
      p ∈ openSeg ((chains e₁ h1)[i₁]'(Nat.lt_of_succ_lt hi1)) ((chains e₁ h1)[i₁ + 1]'hi1) →
      p ∈ openSeg ((chains e₂ h2)[i₂]'(Nat.lt_of_succ_lt hi2)) ((chains e₂ h2)[i₂ + 1]'hi2) →
      p ∈ X) :
    (G.edgeFinset.card : ℝ) ^ 3 ≤
      64 * (Q.card : ℝ) ^ 2 * (X.card : ℝ) + 64 * (Q.card : ℝ) ^ 3 := by
  by_cases hQ3 : Q.card < 3
  · have he_le : G.edgeFinset.card ≤ Q.card := by
      have hcard : G.edgeFinset.card ≤ (Fintype.card Q).choose 2 := by
        have hsub : G.edgeFinset ⊆ (Finset.univ : Finset (Sym2 Q)).filter (fun e => ¬ e.IsDiag) := by
          intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          induction e using Sym2.ind with
          | _ u v => exact (SimpleGraph.mem_edgeFinset.mp he).ne
        have h1 := Finset.card_le_card hsub
        have h2 : ((Finset.univ : Finset (Sym2 Q)).filter (fun e => ¬ e.IsDiag)).card =
            (Fintype.card Q).choose 2 := by
          rw [← Finset.card_univ, ← Finset.card_powersetCard 2 (Finset.univ : Finset Q)]
          refine Finset.card_bij (fun e _ => (Finset.univ : Finset Q).filter (· ∈ e)) ?_ ?_ ?_
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
            induction e using Sym2.ind with
            | _ u v =>
              have huv : u ≠ v := he
              have heq : (Finset.univ : Finset Q).filter (· ∈ s(u, v)) = {u, v} := by
                ext z; simp [Sym2.mem_iff]
              rw [heq, Finset.mem_powersetCard]
              exact ⟨Finset.subset_univ _, Finset.card_pair huv⟩
          · intro e₁ h1 e₂ h2 heq
            induction e₁ using Sym2.ind with
            | _ u₁ v₁ =>
              induction e₂ using Sym2.ind with
              | _ u₂ v₂ =>
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
                have hu1 : u₁ ∈ s(u₂, v₂) := by
                  have : u₁ ∈ (Finset.univ : Finset Q).filter (· ∈ s(u₂, v₂)) := by rw [← heq]; simp
                  exact (Finset.mem_filter.mp this).2
                have hv1 : v₁ ∈ s(u₂, v₂) := by
                  have : v₁ ∈ (Finset.univ : Finset Q).filter (· ∈ s(u₂, v₂)) := by rw [← heq]; simp
                  exact (Finset.mem_filter.mp this).2
                rw [Sym2.mem_iff] at hu1 hv1
                rcases hu1 with rfl | rfl <;> rcases hv1 with rfl | rfl
                · exact absurd rfl h1
                · rfl
                · exact Sym2.eq_swap
                · exact absurd rfl h1
          · intro s hs
            rw [Finset.mem_powersetCard] at hs
            rcases Finset.card_eq_two.mp hs.2 with ⟨u, v, huv, rfl⟩
            refine ⟨s(u, v), by simp [huv], ?_⟩
            ext z; simp [Sym2.mem_iff]
        rw [Fintype.card_coe] at h2 ⊢
        omega
      rw [Fintype.card_coe] at hcard
      have : Q.card.choose 2 ≤ Q.card := by
        interval_cases Q.card <;> decide
      omega
    have he_r : (G.edgeFinset.card : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast he_le
    have hnn1 : 0 ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
    have hnn2 : 0 ≤ 64 * (Q.card : ℝ) ^ 2 * (X.card : ℝ) := by positivity
    have hcub : (G.edgeFinset.card : ℝ) ^ 3 ≤ (Q.card : ℝ) ^ 3 := pow_le_pow_left₀ hnn1 he_r 3
    nlinarith [pow_nonneg (Nat.cast_nonneg Q.card : (0 : ℝ) ≤ Q.card) 3]
  push Not at hQ3
  let X₀ : Finset P2 := X.filter (fun p =>
    ∃ e₁, ∃ h1 : e₁ ∈ G.edgeFinset, ∃ e₂, ∃ h2 : e₂ ∈ G.edgeFinset,
    ∃ (i₁ : ℕ) (hi1 : i₁ + 1 < (chains e₁ h1).length) (i₂ : ℕ) (hi2 : i₂ + 1 < (chains e₂ h2).length),
      (e₁ ≠ e₂ ∨ i₁ ≠ i₂) ∧
      p ∈ openSeg ((chains e₁ h1)[i₁]'(Nat.lt_of_succ_lt hi1)) ((chains e₁ h1)[i₁ + 1]'hi1) ∧
      p ∈ openSeg ((chains e₂ h2)[i₂]'(Nat.lt_of_succ_lt hi2)) ((chains e₂ h2)[i₂ + 1]'hi2))
  let V_int : Finset P2 :=
    G.edgeFinset.attach.biUnion (fun e =>
      ((Finset.range (chains e.1 e.2).length).filter (fun i => 0 < i ∧ i + 1 < (chains e.1 e.2).length)).attach.image
        (fun i => (chains e.1 e.2)[i.1]'(by have := (Finset.mem_filter.mp i.2).1; exact Finset.mem_range.mp this)))
  let W : Finset P2 := Q ∪ V_int ∪ X₀
  have hmem_Vint : ∀ p : P2, p ∈ V_int ↔
      ∃ e, ∃ he : e ∈ G.edgeFinset, ∃ (i : ℕ) (_ : 0 < i) (hi : i + 1 < (chains e he).length),
        (chains e he)[i]'(Nat.lt_of_succ_lt hi) = p := by
    intro p
    simp only [V_int, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_image,
      Subtype.exists, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨e, he, i, ⟨_, h1, h2⟩, rfl⟩; exact ⟨e, he, i, h1, h2, rfl⟩
    · rintro ⟨e, he, i, h1, h2, rfl⟩; exact ⟨e, he, i, ⟨by omega, h1, h2⟩, rfl⟩
  let H : SimpleGraph W := polyGraph chains hseg_ne X₀ W
  let _ : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  exact poly_crossing_core chains hlen hends hint_notQ hint_inj hseg_ne hno_vert_on_seg
    hno_Q_on_seg hnonpar hno_triple X X₀ V_int W H (fun _ _ => Iff.rfl) hX_cover (Finset.card_filter_le _ _)
    (fun p => Finset.mem_filter) hmem_Vint
    (fun p => by simp only [W, Finset.mem_union, or_assoc])
    (le_trans hQ3 (Finset.card_le_card (fun p hp => Finset.mem_union_left _ (Finset.mem_union_left _ hp))))

end JSP000528
