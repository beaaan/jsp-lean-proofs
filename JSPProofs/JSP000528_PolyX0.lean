import JSPProofs.JSP000888
import JSPProofs.JSP000528_RotSys
import JSPProofs.JSP000528_PolyAux

namespace JSP000528
open JSP000888
open scoped Classical

private lemma segPts_idx_inj (X₀ : Finset P2) {a b : P2} (hab : a ≠ b)
    (k₁ k₂ : ℕ) (hk1 : k₁ < (segPts X₀ a b).length) (hk2 : k₂ < (segPts X₀ a b).length)
    (heq : (segPts X₀ a b)[k₁] = (segPts X₀ a b)[k₂]) : k₁ = k₂ := by
  have hmono : ∀ m₁ m₂ (hm1 : m₁ < (segPts X₀ a b).length) (hm2 : m₂ < (segPts X₀ a b).length),
      m₁ < m₂ → segParam a b (segPts X₀ a b)[m₁] < segParam a b (segPts X₀ a b)[m₂] := by
    intro m₁ m₂ hm1 hm2 hlt
    induction hlt with
    | refl => exact (segPts_param_lt X₀ hab m₁ hm2).1
    | @step m _ ih => exact lt_trans (ih (by omega)) (segPts_param_lt X₀ hab m hm2).1
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exfalso; linarith [hmono k₁ k₂ hk1 hk2 hlt, congrArg (segParam a b) heq]
  · rfl
  · exfalso; linarith [hmono k₂ k₁ hk2 hk1 hgt, congrArg (segParam a b) heq]

private lemma segPts_mem_of_X0 (X₀ : Finset P2) {a b p : P2} (hab : a ≠ b)
    (hpX : p ∈ X₀) (hpo : p ∈ openSeg a b) :
    ∃ r, 0 < r ∧ ∃ hr' : r + 1 < (segPts X₀ a b).length, (segPts X₀ a b)[r] = p := by
  let T := segParams X₀ a b
  have hmemT : segParam a b p ∈ T :=
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpX, hpo⟩, rfl⟩)
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmemT
  refine ⟨idx + 1, by omega, by simp [segPts]; omega, ?_⟩
  simp only [segPts, List.cons_append, List.getElem_cons_succ]
  rw [List.getElem_append_left (by simp; omega), List.getElem_map, hget]
  exact (affine_of_mem_openSeg hab hpo).2.2.symm

set_option maxHeartbeats 800000 in
lemma poly_deg_X0 {Q : Finset P2} {G : SimpleGraph Q} [DecidableRel G.Adj]
    (chains : ∀ e ∈ G.edgeFinset, List P2)
    (hseg_ne : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (hi : i + 1 < (chains e he).length),
      (chains e he)[i] ≠ (chains e he)[i + 1])
    (hno_vert_on_seg : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (hi : i + 1 < (chains e he).length)
      (e' : Sym2 Q) (he' : e' ∈ G.edgeFinset) (j : ℕ) (hj : j < (chains e' he').length),
      (chains e' he')[j] ∉ openSeg (chains e he)[i] (chains e he)[i + 1])
    (hnonpar : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (i₁ : ℕ) (hi1 : i₁ + 1 < (chains e₁ h1).length)
      (i₂ : ℕ) (hi2 : i₂ + 1 < (chains e₂ h2).length),
      (e₁ ≠ e₂ ∨ i₁ ≠ i₂) →
      (openSeg (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1] ∩
       openSeg (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1]).Nonempty →
      cross2 (sub2 (chains e₁ h1)[i₁ + 1] (chains e₁ h1)[i₁])
             (sub2 (chains e₂ h2)[i₂ + 1] (chains e₂ h2)[i₂]) ≠ 0)
    (hno_triple : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset) e₃ (h3 : e₃ ∈ G.edgeFinset)
      (i₁ : ℕ) (hi1 : i₁ + 1 < (chains e₁ h1).length)
      (i₂ : ℕ) (hi2 : i₂ + 1 < (chains e₂ h2).length)
      (i₃ : ℕ) (hi3 : i₃ + 1 < (chains e₃ h3).length) (p : P2),
      p ∈ openSeg (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1] →
      p ∈ openSeg (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1] →
      p ∈ openSeg (chains e₃ h3)[i₃] (chains e₃ h3)[i₃ + 1] →
      (e₁ = e₂ ∧ i₁ = i₂) ∨ (e₁ = e₃ ∧ i₁ = i₃) ∨ (e₂ = e₃ ∧ i₂ = i₃))
    (X₀ W : Finset P2)
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hH_adj : ∀ u v : W, H.Adj u v ↔
      ∃ e, ∃ he : e ∈ G.edgeFinset, ∃ (i : ℕ) (hi : i + 1 < (chains e he).length)
        (r : ℕ) (hr : r + 1 < (segPts X₀ (chains e he)[i] (chains e he)[i + 1]).length),
        polyIsSubseg chains X₀ W e he i hi r hr u v)
    (hX₀_spec : ∀ p ∈ X₀,
      ∃ e₁, ∃ h1 : e₁ ∈ G.edgeFinset, ∃ e₂, ∃ h2 : e₂ ∈ G.edgeFinset,
      ∃ (i₁ : ℕ) (_ : i₁ + 1 < (chains e₁ h1).length) (i₂ : ℕ) (_ : i₂ + 1 < (chains e₂ h2).length),
        (e₁ ≠ e₂ ∨ i₁ ≠ i₂) ∧
        p ∈ openSeg (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1] ∧
        p ∈ openSeg (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1])
    (hsegPts_mem_W : ∀ e (he : e ∈ G.edgeFinset) (i : ℕ) (hi : i + 1 < (chains e he).length)
      (r : ℕ) (hr : r < (segPts X₀ (chains e he)[i] (chains e he)[i + 1]).length),
      (segPts X₀ (chains e he)[i] (chains e he)[i + 1])[r] ∈ W)
    (R : RotSys W {p : W × W // H.Adj p.1 p.2})
    (hR_src : ∀ d, R.src d = d.1.1)
    (hR_deg4 : ∀ (x a b c d : W)
      (ha : H.Adj x a)
      (hb : H.Adj x b)
      (hc : H.Adj x c)
      (hd : H.Adj x d),
      (∀ y : W, H.Adj x y → y = a ∨ y = b ∨ y = c ∨ y = d) →
      0 < orient x.1 a.1 b.1 → 0 < orient x.1 b.1 c.1 →
      0 < orient x.1 c.1 d.1 → 0 < orient x.1 d.1 a.1 →
      R.σ ⟨(x, a), ha⟩ = ⟨(x, b), hb⟩ ∧ R.σ ⟨(x, b), hb⟩ = ⟨(x, c), hc⟩ ∧
      R.σ ⟨(x, c), hc⟩ = ⟨(x, d), hd⟩ ∧ R.σ ⟨(x, d), hd⟩ = ⟨(x, a), ha⟩)
    (e₁ : Sym2 Q) (h1 : e₁ ∈ G.edgeFinset) (i₁ : ℕ) (hi1 : i₁ + 1 < (chains e₁ h1).length)
    (r₁ : ℕ) (hr1 : 0 < r₁) (hr1' : r₁ + 1 < (segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1]).length)
    (x u_in u_out : W)
    (hx_eq : x.1 = (segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1])[r₁])
    (hu_in_eq : u_in.1 = (segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1])[r₁ - 1]'(by omega))
    (hu_out_eq : u_out.1 = (segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1])[r₁ + 1]'hr1')
    (hin : H.Adj x u_in) (hout : H.Adj x u_out) :
    (Finset.univ.filter (fun z : {p : W × W // H.Adj p.1 p.2} => R.src z = x)).card = 4 ∧
    R.σ (R.σ ⟨(x, u_in), hin⟩) = ⟨(x, u_out), hout⟩ := by
  classical
  have hsegPts_mem_closed := fun (a b : P2) (hab : a ≠ b) r hr => segPts_mem_closed X₀ hab r hr
  have hsegPts_param_lt := fun (a b : P2) (hab : a ≠ b) r hr => segPts_param_lt X₀ hab r hr
  let L₁ := segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1]
  have hL1_eq : L₁.length = (segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1]).length := rfl
  obtain ⟨hxX0, hx_o1⟩ := (hsegPts_mem_closed _ _ (hseg_ne e₁ h1 i₁ hi1) r₁ (by omega)).2.2 hr1 hr1'
  rw [← hx_eq] at hxX0 hx_o1
  -- Since `x.1 ∈ X₀`, find a second segment `(e₂, i₂) ≠ (e₁, i₁)` whose open segment contains `x.1`!
  obtain ⟨ea, ha, eb, hb, ia, hia, ib, hib, hne_ab, hxa, hxb⟩ := hX₀_spec _ hxX0
  have hex2 : ∃ e₂, ∃ h2 : e₂ ∈ G.edgeFinset, ∃ (i₂ : ℕ) (hi2 : i₂ + 1 < (chains e₂ h2).length),
      (e₁ ≠ e₂ ∨ i₁ ≠ i₂) ∧ x.1 ∈ openSeg (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1] := by
    by_cases hsame : e₁ = ea ∧ i₁ = ia
    · rcases hsame with ⟨rfl, rfl⟩
      exact ⟨eb, hb, ib, hib, hne_ab, hxb⟩
    · exact ⟨ea, ha, ia, hia, by by_contra h; push Not at h; exact hsame h, hxa⟩
  obtain ⟨e₂, h2, i₂, hi2, hne12, hx_o2⟩ := hex2
  let L₂ := segPts X₀ (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1]
  have hL2_eq : L₂.length = (segPts X₀ (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1]).length := rfl
  obtain ⟨r₂, hr2, hr2', hx_L2⟩ := segPts_mem_of_X0 X₀ (hseg_ne e₂ h2 i₂ hi2) hxX0 hx_o2
  let v_in : W := ⟨L₂[r₂ - 1]'(by omega), hsegPts_mem_W e₂ h2 i₂ hi2 (r₂ - 1) (by omega)⟩
  let v_out : W := ⟨L₂[r₂ + 1]'hr2', hsegPts_mem_W e₂ h2 i₂ hi2 (r₂ + 1) hr2'⟩
  have hvin : H.Adj x v_in := (hH_adj x v_in).mpr ⟨e₂, h2, i₂, hi2, r₂ - 1, by omega, by
    unfold polyIsSubseg; rw [Sym2.eq_swap]; congr 1
    · change x.1 = L₂[r₂ - 1 + 1]; rw [← hx_L2]; congr 1; omega⟩
  have hvout : H.Adj x v_out := (hH_adj x v_out).mpr ⟨e₂, h2, i₂, hi2, r₂, hr2', by
    unfold polyIsSubseg; congr 1; exact hx_L2.symm⟩
  -- Every neighbor `y` of `x` in `H` is one of `{u_in, u_out, v_in, v_out}`!
  have hnbrs : ∀ y : W, H.Adj x y → y = u_in ∨ y = u_out ∨ y = v_in ∨ y = v_out := by
    intro y hadj_xy
    rcases (hH_adj x y).mp hadj_xy with ⟨e', he', j, hj, r, hr, hsub⟩
    unfold polyIsSubseg at hsub
    have hx_eq_seg : x.1 = (segPts X₀ (chains e' he')[j] (chains e' he')[j + 1])[r] ∨
                     x.1 = (segPts X₀ (chains e' he')[j] (chains e' he')[j + 1])[r + 1] := by
      rw [Sym2.eq_iff] at hsub
      rcases hsub with ⟨a, _⟩ | ⟨a, _⟩
      · exact Or.inl a
      · exact Or.inr a
    have hj0 : j < (chains e' he').length := Nat.lt_of_succ_lt hj
    -- `x.1` CANNOT be an endpoint of `(chains e' he')[j] .. [j+1]` (since `x.1 ∈ X₀`, disjoint from `Q ∪ V_int`)!
    have hx_not_end : ∀ k (hk : k < (segPts X₀ ((chains e' he')[j]'hj0) ((chains e' he')[j + 1]'hj)).length),
        x.1 = (segPts X₀ ((chains e' he')[j]'hj0) ((chains e' he')[j + 1]'hj))[k]'hk →
        0 < k ∧ k + 1 < (segPts X₀ ((chains e' he')[j]'hj0) ((chains e' he')[j + 1]'hj)).length ∧
        x.1 ∈ openSeg ((chains e' he')[j]'hj0) ((chains e' he')[j + 1]'hj) := by
      intro k hk hxk
      obtain ⟨h0, h1', hmid⟩ := hsegPts_mem_closed _ _ (hseg_ne e' he' j hj) k hk
      have hk0 : 0 < k := by
        by_contra h; have hk0' : k = 0 := by omega
        rw [(h0 hk0').1] at hxk
        exact hno_vert_on_seg e₁ h1 i₁ hi1 e' he' j hj0 (hxk ▸ hx_o1)
      have hk1 : k + 1 < (segPts X₀ ((chains e' he')[j]'hj0) ((chains e' he')[j + 1]'hj)).length := by
        by_contra h; have hk1' : k + 1 = (segPts X₀ ((chains e' he')[j]'hj0) ((chains e' he')[j + 1]'hj)).length := by omega
        rw [(h1' hk1').1] at hxk
        exact hno_vert_on_seg e₁ h1 i₁ hi1 e' he' (j + 1) hj (hxk ▸ hx_o1)
      exact ⟨hk0, hk1, hxk ▸ (hmid hk0 hk1).2⟩
    have hx_open' : x.1 ∈ openSeg ((chains e' he')[j]'hj0) ((chains e' he')[j + 1]'hj) := by
      rcases hx_eq_seg with h | h
      · exact (hx_not_end r (Nat.lt_of_succ_lt hr) h).2.2
      · exact (hx_not_end (r + 1) hr h).2.2
    -- By `hno_triple`, `(e', j)` MUST equal `(e₁, i₁)` or `(e₂, i₂)`!
    have hseg_or : (e' = e₁ ∧ j = i₁) ∨ (e' = e₂ ∧ j = i₂) := by
      rcases hno_triple e₁ h1 e₂ h2 e' he' i₁ hi1 i₂ hi2 j hj x.1 hx_o1 hx_o2 hx_open' with
        ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exfalso; rcases hne12 with h | h; exact h a; exact h b
      · exact Or.inl ⟨a.symm, b.symm⟩
      · exact Or.inr ⟨a.symm, b.symm⟩
    clear hx_not_end hx_open' hadj_xy hj0
    rcases hseg_or with ⟨he'_eq, hj'_eq⟩ | ⟨he'_eq, hj'_eq⟩
    · subst e'; subst j
      rcases hx_eq_seg with hx_r | hx_r1
      · have hrr1 : r = r₁ := (segPts_idx_inj X₀ (hseg_ne e₁ h1 i₁ hi1) r₁ r (Nat.lt_of_succ_lt hr1') (Nat.lt_of_succ_lt hr) (hx_eq.symm.trans hx_r)).symm
        subst hrr1; right; left; apply Subtype.ext
        rw [Sym2.eq_iff] at hsub
        rcases hsub with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact hb.trans hu_out_eq.symm
        · exfalso; linarith [(hsegPts_param_lt _ _ (hseg_ne e₁ h1 i₁ hi1) r hr).1,
            congrArg (segParam (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1]) (hx_r.symm.trans ha)]
      · have hrr1 : r + 1 = r₁ := (segPts_idx_inj X₀ (hseg_ne e₁ h1 i₁ hi1) r₁ (r + 1) (Nat.lt_of_succ_lt hr1') hr (hx_eq.symm.trans hx_r1)).symm
        have hreq : r = r₁ - 1 := by omega
        subst hreq; left; apply Subtype.ext
        rw [Sym2.eq_iff] at hsub
        rcases hsub with ⟨ha, _⟩ | ⟨_, hb⟩
        · exfalso; linarith [(hsegPts_param_lt _ _ (hseg_ne e₁ h1 i₁ hi1) (r₁ - 1) hr).1,
            congrArg (segParam (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1]) (ha.symm.trans hx_r1)]
        · exact hb.trans hu_in_eq.symm
    · subst e'; subst j
      rcases hx_eq_seg with hx_r | hx_r1
      · have hrr2 : r = r₂ := (segPts_idx_inj X₀ (hseg_ne e₂ h2 i₂ hi2) r₂ r (Nat.lt_of_succ_lt hr2') (Nat.lt_of_succ_lt hr) (hx_L2.trans hx_r)).symm
        subst hrr2; right; right; right; apply Subtype.ext
        rw [Sym2.eq_iff] at hsub
        rcases hsub with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact hb
        · exfalso; linarith [(hsegPts_param_lt _ _ (hseg_ne e₂ h2 i₂ hi2) r hr).1,
            congrArg (segParam (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1]) (hx_r.symm.trans ha)]
      · have hrr2 : r + 1 = r₂ := (segPts_idx_inj X₀ (hseg_ne e₂ h2 i₂ hi2) r₂ (r + 1) (Nat.lt_of_succ_lt hr2') hr (hx_L2.trans hx_r1)).symm
        have hreq : r = r₂ - 1 := by omega
        subst hreq; right; right; left; apply Subtype.ext
        rw [Sym2.eq_iff] at hsub
        rcases hsub with ⟨ha, _⟩ | ⟨_, hb⟩
        · exfalso; linarith [(hsegPts_param_lt _ _ (hseg_ne e₂ h2 i₂ hi2) (r₂ - 1) hr).1,
            congrArg (segParam (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1]) (ha.symm.trans hx_r1)]
        · exact hb
  -- Check `x.1 ∈ openSeg u_in.1 u_out.1` and `x.1 ∈ openSeg v_in.1 v_out.1` and `cross2 ≠ 0`!
  have hx_open_u : x.1 ∈ openSeg u_in.1 u_out.1 := by
    obtain ⟨hlt1, _, _, haff_in, haff_x⟩ := hsegPts_param_lt _ _ (hseg_ne e₁ h1 i₁ hi1) (r₁ - 1) (by omega)
    obtain ⟨hlt2, _, _, _, haff_out⟩ := hsegPts_param_lt _ _ (hseg_ne e₁ h1 i₁ hi1) r₁ hr1'
    have hidx : r₁ - 1 + 1 = r₁ := by omega
    simp only [hidx] at hlt1 haff_x
    rw [hx_eq, hu_in_eq, hu_out_eq]
    exact openSeg_of_affine_between hlt1 hlt2 haff_in haff_x haff_out
  have hx_open_v : x.1 ∈ openSeg v_in.1 v_out.1 := by
    obtain ⟨hlt1, _, _, haff_in, haff_x⟩ := hsegPts_param_lt _ _ (hseg_ne e₂ h2 i₂ hi2) (r₂ - 1) (by omega)
    obtain ⟨hlt2, _, _, _, haff_out⟩ := hsegPts_param_lt _ _ (hseg_ne e₂ h2 i₂ hi2) r₂ hr2'
    have hidx : r₂ - 1 + 1 = r₂ := by omega
    simp only [hidx] at hlt1 haff_x
    have h1_lt : segParam (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1] v_in.1 <
        segParam (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1] x.1 := by rw [← hx_L2]; exact hlt1
    have h2_lt : segParam (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1] x.1 <
        segParam (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1] v_out.1 := by rw [← hx_L2]; exact hlt2
    have hax : x.1 = ((1 - segParam (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1] x.1) * (chains e₂ h2)[i₂].1 +
                      segParam (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1] x.1 * (chains e₂ h2)[i₂ + 1].1,
                      (1 - segParam (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1] x.1) * (chains e₂ h2)[i₂].2 +
                      segParam (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1] x.1 * (chains e₂ h2)[i₂ + 1].2) := by
      rw [← hx_L2]; exact haff_x
    exact openSeg_of_affine_between h1_lt h2_lt haff_in hax haff_out
  have hnonpar_uv : cross2 (sub2 u_out.1 u_in.1) (sub2 v_out.1 v_in.1) ≠ 0 := by
    have hnp := hnonpar e₁ h1 e₂ h2 i₁ hi1 i₂ hi2 hne12 ⟨x.1, hx_o1, hx_o2⟩
    obtain ⟨hlt1, _, _, haff_in1, _⟩ := hsegPts_param_lt _ _ (hseg_ne e₁ h1 i₁ hi1) (r₁ - 1) (by omega)
    obtain ⟨hlt2, _, _, _, haff_out1⟩ := hsegPts_param_lt _ _ (hseg_ne e₁ h1 i₁ hi1) r₁ hr1'
    obtain ⟨hlt3, _, _, haff_in2, _⟩ := hsegPts_param_lt _ _ (hseg_ne e₂ h2 i₂ hi2) (r₂ - 1) (by omega)
    obtain ⟨hlt4, _, _, _, haff_out2⟩ := hsegPts_param_lt _ _ (hseg_ne e₂ h2 i₂ hi2) r₂ hr2'
    have hi1' : r₁ - 1 + 1 = r₁ := by omega
    have hi2' : r₂ - 1 + 1 = r₂ := by omega
    simp only [hi1'] at hlt1; simp only [hi2'] at hlt3
    rw [hu_in_eq, hu_out_eq]
    have hdt1 : 0 < segParam (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1] (segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1])[r₁ + 1] -
        segParam (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1] (segPts X₀ (chains e₁ h1)[i₁] (chains e₁ h1)[i₁ + 1])[r₁ - 1] := sub_pos.mpr (lt_trans hlt1 hlt2)
    have hdt2 : 0 < segParam (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1] v_out.1 -
        segParam (chains e₂ h2)[i₂] (chains e₂ h2)[i₂ + 1] v_in.1 := sub_pos.mpr (lt_trans hlt3 hlt4)
    rw [cross2_of_affine_subseg haff_in1 haff_out1 haff_in2 haff_out2]
    exact mul_ne_zero (mul_ne_zero (ne_of_gt hdt1) (ne_of_gt hdt2)) hnp
  -- Deduce strict CCW 4-cycle order from `crossing_four_orient`!
  rcases crossing_four_orient hx_open_u hx_open_v hnonpar_uv with ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩
  · have ⟨s1, s2, _, _⟩ := hR_deg4 x u_in v_in u_out v_out hin hvin hout hvout
      (fun y hy => by
        rcases hnbrs y hy with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))) o1 o2 o3 o4
    have hne_01 : u_in ≠ v_in := fun h => by rw [h, orient_self_right] at o1; linarith
    have hne_02 : u_in ≠ u_out := fun h => hnonpar_uv (by simp [h, cross2, sub2])
    have hne_03 : u_in ≠ v_out := fun h => by rw [h, orient_self_right] at o4; linarith
    have hne_12 : v_in ≠ u_out := fun h => by rw [h, orient_self_right] at o2; linarith
    have hne_13 : v_in ≠ v_out := fun h => hnonpar_uv (by simp [h, cross2, sub2])
    have hne_23 : u_out ≠ v_out := fun h => by rw [h, orient_self_right] at o3; linarith
    have hfib : Finset.univ.filter (fun z : {p : W × W // H.Adj p.1 p.2} => R.src z = x) =
        {⟨(x, u_in), hin⟩, ⟨(x, v_in), hvin⟩, ⟨(x, u_out), hout⟩, ⟨(x, v_out), hvout⟩} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, hR_src]
      constructor
      · intro hzx
        rcases hnbrs z.1.2 (hzx ▸ z.2) with h | h | h | h
        · left; exact Subtype.ext (Prod.ext hzx h)
        · right; right; left; exact Subtype.ext (Prod.ext hzx h)
        · right; left; exact Subtype.ext (Prod.ext hzx h)
        · right; right; right; exact Subtype.ext (Prod.ext hzx h)
      · rintro (rfl | rfl | rfl | rfl) <;> rfl
    refine ⟨?_, by rw [s1, s2]⟩
    rw [hfib,
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff, true_and, hne_01, hne_02, hne_03, or_self, not_false_eq_true]),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff, true_and, hne_12, hne_13, or_self, not_false_eq_true]),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff, true_and, hne_23, not_false_eq_true]),
      Finset.card_singleton]
  · have ⟨s1, s2, _, _⟩ := hR_deg4 x u_in v_out u_out v_in hin hvout hout hvin
      (fun y hy => by
        rcases hnbrs y hy with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h)) o1 o2 o3 o4
    have hne_01 : u_in ≠ v_out := fun h => by rw [h, orient_self_right] at o1; linarith
    have hne_02 : u_in ≠ u_out := fun h => hnonpar_uv (by simp [h, cross2, sub2])
    have hne_03 : u_in ≠ v_in := fun h => by rw [h, orient_self_right] at o4; linarith
    have hne_12 : v_out ≠ u_out := fun h => by rw [h, orient_self_right] at o2; linarith
    have hne_13 : v_out ≠ v_in := fun h => hnonpar_uv (by simp [h, cross2, sub2])
    have hne_23 : u_out ≠ v_in := fun h => by rw [h, orient_self_right] at o3; linarith
    have hfib : Finset.univ.filter (fun z : {p : W × W // H.Adj p.1 p.2} => R.src z = x) =
        {⟨(x, u_in), hin⟩, ⟨(x, v_out), hvout⟩, ⟨(x, u_out), hout⟩, ⟨(x, v_in), hvin⟩} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, hR_src]
      constructor
      · intro hzx
        rcases hnbrs z.1.2 (hzx ▸ z.2) with h | h | h | h
        · left; exact Subtype.ext (Prod.ext hzx h)
        · right; right; left; exact Subtype.ext (Prod.ext hzx h)
        · right; right; right; exact Subtype.ext (Prod.ext hzx h)
        · right; left; exact Subtype.ext (Prod.ext hzx h)
      · rintro (rfl | rfl | rfl | rfl) <;> rfl
    refine ⟨?_, by rw [s1, s2]⟩
    rw [hfib,
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff, true_and, hne_01, hne_02, hne_03, or_self, not_false_eq_true]),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff, true_and, hne_12, hne_13, or_self, not_false_eq_true]),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton, Subtype.ext_iff, Prod.ext_iff, true_and, hne_23, not_false_eq_true]),
      Finset.card_singleton]

end JSP000528
