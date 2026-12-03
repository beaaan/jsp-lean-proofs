import JSPProofs.JSP000888
import JSPProofs.JSP000528_RotSys
import JSPProofs.JSP000528_Uncross
import JSPProofs.JSP000528_Poly
import JSPProofs.JSP000528_CircAux

namespace JSP000528
open scoped BigOperators
open JSP000888

private lemma left_notMem_openSeg {a b : P2} (hne : a ≠ b) : a ∉ openSeg a b := by
  rintro ⟨t, ht0, _, heq⟩
  apply hne
  have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
  dsimp only at h1 h2
  exact Prod.ext (mul_left_cancel₀ (ne_of_gt ht0) (by linarith))
                 (mul_left_cancel₀ (ne_of_gt ht0) (by linarith))

private lemma right_notMem_openSeg {a b : P2} (hne : a ≠ b) : b ∉ openSeg a b := by
  rintro ⟨t, _, ht1, heq⟩
  apply hne
  have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
  dsimp only at h1 h2
  exact Prod.ext (mul_left_cancel₀ (ne_of_gt (sub_pos.mpr ht1)) (by linarith))
                 (mul_left_cancel₀ (ne_of_gt (sub_pos.mpr ht1)) (by linarith))

private lemma nat_mul_sub_one_add {m d : ℕ} (hm : 1 ≤ m) :
    m * d = (m - 1) * d + d := by
  conv_lhs => rw [← Nat.sub_add_cancel hm]
  rw [Nat.add_mul, one_mul]

private lemma distSq2_self (p : P2) : distSq2 p p = 0 := by
  unfold distSq2 normSq2 sub2; ring

private structure CircData (Q : Finset P2) (G : SimpleGraph Q) [DecidableRel G.Adj]
    (𝒞 : Finset Circle2)
    (circ : ∀ e ∈ G.edgeFinset, Circle2)
    (θ1 θ2 : ∀ e ∈ G.edgeFinset, ℝ) where
  I_pts : Finset P2
  hI_notQ : ∀ w ∈ I_pts, w ∉ Q
  ρ : ℝ
  η : ℝ
  N : ℕ
  hρ_pos : 0 < ρ
  hη_pos : 0 < η
  hN2 : 2 ≤ N
  edgeAt : P2 → Finset {e : Sym2 Q // e ∈ G.edgeFinset}
  hedgeAt_mem : ∀ w ∈ I_pts, ∀ e ∈ edgeAt w, w ∈ openArc (circ e.1 e.2) (θ1 e.1 e.2) (θ2 e.1 e.2)
  idxAt : P2 → {e : Sym2 Q // e ∈ G.edgeFinset} → ℕ
  εOf : P2 → ℝ
  φinOf : P2 → {e : Sym2 Q // e ∈ G.edgeFinset} → ℝ
  φoutOf : P2 → {e : Sym2 Q // e ∈ G.edgeFinset} → ℝ
  β'Of : P2 → {e : Sym2 Q // e ∈ G.edgeFinset} → ℝ
  hsub_no_S : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he)).length)
    (w : P2), w ∈ Q ∪ I_pts →
    w ∉ openArc (circ e he)
      ((splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he))[r]'(Nat.lt_of_succ_lt hr))
      ((splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he))[r + 1]'hr)
  hsub_disj : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) (r₁ : ℕ) (hr1 : r₁ + 1 < (splitAngles I_pts (circ e₁ h1) (θ1 e₁ h1) (θ2 e₁ h1)).length)
    e₂ (h2 : e₂ ∈ G.edgeFinset) (r₂ : ℕ) (hr2 : r₂ + 1 < (splitAngles I_pts (circ e₂ h2) (θ1 e₂ h2) (θ2 e₂ h2)).length),
    (e₁ ≠ e₂ ∨ r₁ ≠ r₂) →
    Disjoint
      (openArc (circ e₁ h1)
        ((splitAngles I_pts (circ e₁ h1) (θ1 e₁ h1) (θ2 e₁ h1))[r₁]'(Nat.lt_of_succ_lt hr1))
        ((splitAngles I_pts (circ e₁ h1) (θ1 e₁ h1) (θ2 e₁ h1))[r₁ + 1]'hr1))
      (openArc (circ e₂ h2)
        ((splitAngles I_pts (circ e₂ h2) (θ1 e₂ h2) (θ2 e₂ h2))[r₂]'(Nat.lt_of_succ_lt hr2))
        ((splitAngles I_pts (circ e₂ h2) (θ1 e₂ h2) (θ2 e₂ h2))[r₂ + 1]'hr2))
  hsub_end_mem_S : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r < (splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he)).length),
    (circ e he).pt ((splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he))[r]'hr) ∈ Q ∪ I_pts
  hρ_sep : ∀ w₁ ∈ Q ∪ I_pts, ∀ w₂ ∈ Q ∪ I_pts, w₁ ≠ w₂ → 4 * ρ < Real.sqrt (distSq2 w₁ w₂)
  hρ_rad : ∀ C ∈ 𝒞, ρ < C.radius
  hδ_props : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he)).length),
    let C := circ e he
    let δ := trimDelta C ρ
    let a := (splitAngles I_pts C (θ1 e he) (θ2 e he))[r]'(Nat.lt_of_succ_lt hr)
    let b := (splitAngles I_pts C (θ1 e he) (θ2 e he))[r + 1]'hr
    0 < δ ∧ δ < Real.pi / 6 ∧ 4 * δ < b - a ∧ 4 * δ < 2 * Real.pi - (b - a) ∧
    4 * C.radius ^ 2 * Real.sin (δ / 2) ^ 2 = ρ ^ 2
  hnonEnd_far : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he)).length)
    (w : P2), w ∈ Q ∪ I_pts →
    w ≠ (circ e he).pt ((splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he))[r]'(Nat.lt_of_succ_lt hr)) →
    w ≠ (circ e he).pt ((splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he))[r + 1]'hr) →
    ∀ p ∈ closedArc (circ e he)
      ((splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he))[r]'(Nat.lt_of_succ_lt hr))
      ((splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he))[r + 1]'hr),
    3 * ρ < Real.sqrt (distSq2 p w)
  htrim_far : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) (r₁ : ℕ) (hr1 : r₁ + 1 < (splitAngles I_pts (circ e₁ h1) (θ1 e₁ h1) (θ2 e₁ h1)).length)
    e₂ (h2 : e₂ ∈ G.edgeFinset) (r₂ : ℕ) (hr2 : r₂ + 1 < (splitAngles I_pts (circ e₂ h2) (θ1 e₂ h2) (θ2 e₂ h2)).length),
    (e₁ ≠ e₂ ∨ r₁ ≠ r₂) →
    ∀ p ∈ closedArc (circ e₁ h1)
      (((splitAngles I_pts (circ e₁ h1) (θ1 e₁ h1) (θ2 e₁ h1))[r₁]'(Nat.lt_of_succ_lt hr1)) + trimDelta (circ e₁ h1) ρ)
      (((splitAngles I_pts (circ e₁ h1) (θ1 e₁ h1) (θ2 e₁ h1))[r₁ + 1]'hr1) - trimDelta (circ e₁ h1) ρ),
    ∀ q ∈ closedArc (circ e₂ h2)
      (((splitAngles I_pts (circ e₂ h2) (θ1 e₂ h2) (θ2 e₂ h2))[r₂]'(Nat.lt_of_succ_lt hr2)) + trimDelta (circ e₂ h2) ρ)
      (((splitAngles I_pts (circ e₂ h2) (θ1 e₂ h2) (θ2 e₂ h2))[r₂ + 1]'hr2) - trimDelta (circ e₂ h2) ρ),
    η < Real.sqrt (distSq2 p q)
  hh_props : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he)).length),
    let C := circ e he
    let δ := trimDelta C ρ
    let a := (splitAngles I_pts C (θ1 e he) (θ2 e he))[r]'(Nat.lt_of_succ_lt hr)
    let b := (splitAngles I_pts C (θ1 e he) (θ2 e he))[r + 1]'hr
    let h := (b - a - 2 * δ) / (N : ℝ)
    0 < h ∧ h < Real.pi / 3 ∧ h < 2 * (Real.sin (3 * δ / 2) - Real.sin (δ / 2)) ∧
    C.radius * h < η / 3 ∧ C.radius * h < ρ
  hidxAt_spec : ∀ w (_ : w ∈ I_pts) (e : {e : Sym2 Q // e ∈ G.edgeFinset}) (_ : e ∈ edgeAt w),
    0 < idxAt w e ∧ ∃ hr : idxAt w e + 1 < (splitAngles I_pts (circ e.1 e.2) (θ1 e.1 e.2) (θ2 e.1 e.2)).length,
      (circ e.1 e.2).pt ((splitAngles I_pts (circ e.1 e.2) (θ1 e.1 e.2) (θ2 e.1 e.2))[idxAt w e]'(Nat.lt_of_succ_lt hr)) = w
  hidxAt_uniq : ∀ w (_ : w ∈ I_pts) (e : {e : Sym2 Q // e ∈ G.edgeFinset})
    (r : ℕ) (_ : 0 < r) (hr2 : r + 1 < (splitAngles I_pts (circ e.1 e.2) (θ1 e.1 e.2) (θ2 e.1 e.2)).length),
    (circ e.1 e.2).pt ((splitAngles I_pts (circ e.1 e.2) (θ1 e.1 e.2) (θ2 e.1 e.2))[r]'(Nat.lt_of_succ_lt hr2)) = w →
    e ∈ edgeAt w ∧ idxAt w e = r
  hinner_spec : ∀ w (_ : w ∈ I_pts),
    0 < εOf w ∧ εOf w ≤ Real.pi / 6 ∧
    (∀ e ∈ edgeAt w,
      annPt w ρ (φinOf w e) = (circ e.1 e.2).pt ((splitAngles I_pts (circ e.1 e.2) (θ1 e.1 e.2) (θ2 e.1 e.2)).getD (idxAt w e) 0 - trimDelta (circ e.1 e.2) ρ) ∧
      annPt w ρ (φoutOf w e) = (circ e.1 e.2).pt ((splitAngles I_pts (circ e.1 e.2) (θ1 e.1 e.2) (θ2 e.1 e.2)).getD (idxAt w e) 0 + trimDelta (circ e.1 e.2) ρ) ∧
      |β'Of w e - φoutOf w e| < εOf w) ∧
    (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, e₁ ≠ e₂ →
      Real.cos (φinOf w e₁ - φinOf w e₂) ≤ Real.cos (2 * εOf w) ∧
      Real.cos (φoutOf w e₁ - φoutOf w e₂) ≤ Real.cos (2 * εOf w)) ∧
    (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w,
      Real.cos (φinOf w e₁ - φoutOf w e₂) ≤ Real.cos (2 * εOf w)) ∧
    (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, ∀ e₃ ∈ edgeAt w, ∀ p : P2,
      p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₁)) (annPt w (ρ / 2) (β'Of w e₁)) →
      p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₂)) (annPt w (ρ / 2) (β'Of w e₂)) →
      p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₃)) (annPt w (ρ / 2) (β'Of w e₃)) →
      e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃)

private noncomputable def CircData.angsOf {Q : Finset P2} {G : SimpleGraph Q} [DecidableRel G.Adj]
    {𝒞 : Finset Circle2} {circ : ∀ e ∈ G.edgeFinset, Circle2} {θ1 θ2 : ∀ e ∈ G.edgeFinset, ℝ}
    (d : CircData Q G 𝒞 circ θ1 θ2) (e : Sym2 Q) (he : e ∈ G.edgeFinset) : List ℝ :=
  splitAngles d.I_pts (circ e he) (θ1 e he) (θ2 e he)

private noncomputable def CircData.chains {Q : Finset P2} {G : SimpleGraph Q} [DecidableRel G.Adj]
    {𝒞 : Finset Circle2} {circ : ∀ e ∈ G.edgeFinset, Circle2} {θ1 θ2 : ∀ e ∈ G.edgeFinset, ℝ}
    (d : CircData Q G 𝒞 circ θ1 θ2) (e : Sym2 Q) (he : e ∈ G.edgeFinset) : List P2 :=
  arcChain (circ e he) (d.angsOf e he) (trimDelta (circ e he) d.ρ) d.N
    (fun r => let w := (circ e he).pt ((d.angsOf e he).getD r 0); annPt w (d.ρ / 2) (d.φinOf w ⟨e, he⟩))
    (fun r => let w := (circ e he).pt ((d.angsOf e he).getD r 0); annPt w (d.ρ / 2) (d.β'Of w ⟨e, he⟩))

private structure CircIntProps {Q : Finset P2} {G : SimpleGraph Q} [DecidableRel G.Adj]
    {𝒞 : Finset Circle2} {circ : ∀ e ∈ G.edgeFinset, Circle2} {θ1 θ2 : ∀ e ∈ G.edgeFinset, ℝ}
    (d : CircData Q G 𝒞 circ θ1 θ2) : Prop where
  hchain_len : ∀ e (he : e ∈ G.edgeFinset), (d.chains e he).length = ((d.angsOf e he).length - 1) * (d.N + 3)
  hlen : ∀ e (he : e ∈ G.edgeFinset), 2 ≤ (d.chains e he).length
  hends_chain : ∀ e (he : e ∈ G.edgeFinset),
    ∃ u v : Q, e = s(u, v) ∧
      (d.chains e he).head (by have := hlen e he; intro h; simp [h] at this) = u.1 ∧
      (d.chains e he).getLast (by have := hlen e he; intro h; simp [h] at this) = v.1
  htrimmed_ball_prop : ∀ e (he : e ∈ G.edgeFinset) (q : ℕ) (hq : q + 1 < (d.angsOf e he).length)
    (j : ℕ) (_ : j < d.N) (p : P2),
    p ∈ closedSeg (trimmedPt (circ e he) ((d.angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((d.angsOf e he)[q + 1]'hq) (trimDelta (circ e he) d.ρ) d.N j)
                  (trimmedPt (circ e he) ((d.angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((d.angsOf e he)[q + 1]'hq) (trimDelta (circ e he) d.ρ) d.N (j + 1)) →
    (∃ p_arc ∈ closedArc (circ e he)
        (((d.angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) + trimDelta (circ e he) d.ρ)
        (((d.angsOf e he)[q + 1]'hq) - trimDelta (circ e he) d.ρ),
      Real.sqrt (distSq2 p p_arc) < d.η / 3 ∧ Real.sqrt (distSq2 p p_arc) < d.ρ) ∧
    (∀ w ∈ Q ∪ d.I_pts,
      p ≠ (circ e he).pt (((d.angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) + trimDelta (circ e he) d.ρ) →
      p ≠ (circ e he).pt (((d.angsOf e he)[q + 1]'hq) - trimDelta (circ e he) d.ρ) →
      d.ρ ^ 2 < distSq2 p w)
  htrimmed_endpoints : ∀ e (he : e ∈ G.edgeFinset) (q : ℕ) (hq : q + 1 < (d.angsOf e he).length),
    trimmedPt (circ e he) ((d.angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((d.angsOf e he)[q + 1]'hq) (trimDelta (circ e he) d.ρ) d.N 0 =
      (circ e he).pt (((d.angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) + trimDelta (circ e he) d.ρ) ∧
    trimmedPt (circ e he) ((d.angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((d.angsOf e he)[q + 1]'hq) (trimDelta (circ e he) d.ρ) d.N d.N =
      (circ e he).pt (((d.angsOf e he)[q + 1]'hq) - trimDelta (circ e he) d.ρ)
  hballs_disj : ∀ w₁ ∈ Q ∪ d.I_pts, ∀ w₂ ∈ Q ∪ d.I_pts, w₁ ≠ w₂ →
    ∀ p : P2, distSq2 p w₁ ≤ d.ρ ^ 2 → d.ρ ^ 2 < distSq2 p w₂
  hchain_int_cases : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (_ : 0 < k) (hk2 : k + 1 < (d.chains e he).length),
    let q := (k - 1) / (d.N + 3)
    let rem := (k - 1) % (d.N + 3)
    ∃ hq : q + 1 < (d.angsOf e he).length,
    (rem ≤ d.N ∧
      (d.chains e he)[k]'(Nat.lt_of_succ_lt hk2) = trimmedPt (circ e he) ((d.angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((d.angsOf e he)[q + 1]'hq) (trimDelta (circ e he) d.ρ) d.N rem ∧
      (d.chains e he)[k]'(Nat.lt_of_succ_lt hk2) ∈ openArc (circ e he) ((d.angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((d.angsOf e he)[q + 1]'hq) ∧
      (rem = 0 → distSq2 ((d.chains e he)[k]'(Nat.lt_of_succ_lt hk2)) ((circ e he).pt ((d.angsOf e he)[q]'(Nat.lt_of_succ_lt hq))) = d.ρ ^ 2) ∧
      (rem = d.N → distSq2 ((d.chains e he)[k]'(Nat.lt_of_succ_lt hk2)) ((circ e he).pt ((d.angsOf e he)[q + 1]'hq)) = d.ρ ^ 2) ∧
      (0 < rem → rem < d.N → ∀ w ∈ Q ∪ d.I_pts, d.ρ ^ 2 < distSq2 ((d.chains e he)[k]'(Nat.lt_of_succ_lt hk2)) w)) ∨
    (rem = d.N + 1 ∧ q + 1 + 1 < (d.angsOf e he).length ∧
      let w := (circ e he).pt ((d.angsOf e he)[q + 1]'hq)
      w ∈ d.I_pts ∧ ⟨e, he⟩ ∈ d.edgeAt w ∧ d.idxAt w ⟨e, he⟩ = q + 1 ∧
      (d.chains e he)[k]'(Nat.lt_of_succ_lt hk2) = annPt w (d.ρ / 2) (d.φinOf w ⟨e, he⟩)) ∨
    (rem = d.N + 2 ∧ q + 1 + 1 < (d.angsOf e he).length ∧
      let w := (circ e he).pt ((d.angsOf e he)[q + 1]'hq)
      w ∈ d.I_pts ∧ ⟨e, he⟩ ∈ d.edgeAt w ∧ d.idxAt w ⟨e, he⟩ = q + 1 ∧
      (d.chains e he)[k]'(Nat.lt_of_succ_lt hk2) = annPt w (d.ρ / 2) (d.β'Of w ⟨e, he⟩))
  hint_notQ : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (_ : 0 < k) (hk2 : k + 1 < (d.chains e he).length),
    (d.chains e he)[k]'(Nat.lt_of_succ_lt hk2) ∉ Q
  hint_inj : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
    (k₁ k₂ : ℕ) (_ : 0 < k₁) (hk1 : k₁ + 1 < (d.chains e₁ h1).length)
    (_ : 0 < k₂) (hk2 : k₂ + 1 < (d.chains e₂ h2).length),
    (d.chains e₁ h1)[k₁]'(Nat.lt_of_succ_lt hk1) = (d.chains e₂ h2)[k₂]'(Nat.lt_of_succ_lt hk2) → e₁ = e₂ ∧ k₁ = k₂

private def CircSegClass {Q : Finset P2} {G : SimpleGraph Q} [DecidableRel G.Adj]
    {𝒞 : Finset Circle2} {circ : ∀ e ∈ G.edgeFinset, Circle2} {θ1 θ2 : ∀ e ∈ G.edgeFinset, ℝ}
    (d : CircData Q G 𝒞 circ θ1 θ2) : Prop :=
  ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (hk : k + 1 < (d.chains e he).length),
    let a := (d.chains e he)[k]'(Nat.lt_of_succ_lt hk)
    let b := (d.chains e he)[k + 1]'hk
    (a ≠ b) ∧
    ((∃ w ∈ Q, ∃ u : P2, distSq2 u w = d.ρ ^ 2 ∧ openSeg a b = openSeg w u ∧
        (k = 0 ∧ w = (circ e he).pt (θ1 e he) ∧ u = (circ e he).pt (θ1 e he + trimDelta (circ e he) d.ρ) ∨
         k + 2 = (d.chains e he).length ∧ w = (circ e he).pt (θ2 e he) ∧ u = (circ e he).pt (θ2 e he - trimDelta (circ e he) d.ρ))) ∨
     (∃ q, ∃ hq : q + 1 < (d.angsOf e he).length, ∃ j, j < d.N ∧
        0 < k ∧ k + 2 < (d.chains e he).length ∧ q = (k - 1) / (d.N + 3) ∧ j = (k - 1) % (d.N + 3) ∧
        a = trimmedPt (circ e he) ((d.angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((d.angsOf e he)[q + 1]'hq) (trimDelta (circ e he) d.ρ) d.N j ∧
        b = trimmedPt (circ e he) ((d.angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((d.angsOf e he)[q + 1]'hq) (trimDelta (circ e he) d.ρ) d.N (j + 1)) ∨
     (∃ w ∈ d.I_pts, ∃ _ : ⟨e, he⟩ ∈ d.edgeAt w, ∃ γ φ₁ φ₂ : ℝ,
        |φ₁ - γ| < d.εOf w ∧ |φ₂ - γ| < d.εOf w ∧
        (1 : ℝ) / 2 < Real.cos (φ₁ - φ₂) ∧
        openSeg a b = openSeg (annPt w d.ρ φ₁) (annPt w (d.ρ / 2) φ₂) ∧
        ((k - 1) % (d.N + 3) = d.N ∧ (k - 1) / (d.N + 3) + 1 = d.idxAt w ⟨e, he⟩ ∧ γ = d.φinOf w ⟨e, he⟩ ∨
         (k - 1) % (d.N + 3) = d.N + 2 ∧ (k - 1) / (d.N + 3) + 1 = d.idxAt w ⟨e, he⟩ ∧ γ = d.φoutOf w ⟨e, he⟩)) ∨
     (∃ w ∈ d.I_pts, ∃ _ : ⟨e, he⟩ ∈ d.edgeAt w,
        (k - 1) % (d.N + 3) = d.N + 1 ∧ (k - 1) / (d.N + 3) + 1 = d.idxAt w ⟨e, he⟩ ∧
        a = annPt w (d.ρ / 2) (d.φinOf w ⟨e, he⟩) ∧ b = annPt w (d.ρ / 2) (d.β'Of w ⟨e, he⟩)))

private def CircInterOnlyInner {Q : Finset P2} {G : SimpleGraph Q} [DecidableRel G.Adj]
    {𝒞 : Finset Circle2} {circ : ∀ e ∈ G.edgeFinset, Circle2} {θ1 θ2 : ∀ e ∈ G.edgeFinset, ℝ}
    (d : CircData Q G 𝒞 circ θ1 θ2) : Prop :=
  ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
    (k₁ : ℕ) (hk1 : k₁ + 1 < (d.chains e₁ h1).length)
    (k₂ : ℕ) (hk2 : k₂ + 1 < (d.chains e₂ h2).length) (p : P2),
    (e₁ ≠ e₂ ∨ k₁ ≠ k₂) →
    p ∈ openSeg ((d.chains e₁ h1)[k₁]'(Nat.lt_of_succ_lt hk1)) ((d.chains e₁ h1)[k₁ + 1]'hk1) →
    p ∈ openSeg ((d.chains e₂ h2)[k₂]'(Nat.lt_of_succ_lt hk2)) ((d.chains e₂ h2)[k₂ + 1]'hk2) →
    ∃ w ∈ d.I_pts, ∃ _ : ⟨e₁, h1⟩ ∈ d.edgeAt w, ∃ _ : ⟨e₂, h2⟩ ∈ d.edgeAt w,
      e₁ ≠ e₂ ∧
      (d.chains e₁ h1)[k₁]'(Nat.lt_of_succ_lt hk1) = annPt w (d.ρ / 2) (d.φinOf w ⟨e₁, h1⟩) ∧
      (d.chains e₁ h1)[k₁ + 1]'hk1 = annPt w (d.ρ / 2) (d.β'Of w ⟨e₁, h1⟩) ∧
      (d.chains e₂ h2)[k₂]'(Nat.lt_of_succ_lt hk2) = annPt w (d.ρ / 2) (d.φinOf w ⟨e₂, h2⟩) ∧
      (d.chains e₂ h2)[k₂ + 1]'hk2 = annPt w (d.ρ / 2) (d.β'Of w ⟨e₂, h2⟩)

set_option maxHeartbeats 800000 in
private lemma circ_mk_int_props {Q : Finset P2} {G : SimpleGraph Q} [DecidableRel G.Adj]
    {𝒞 : Finset Circle2}
    {circ : ∀ e ∈ G.edgeFinset, Circle2}
    (hcirc_mem : ∀ e (he : e ∈ G.edgeFinset), circ e he ∈ 𝒞)
    {θ1 θ2 : ∀ e ∈ G.edgeFinset, ℝ}
    (hθ_lt : ∀ e (he : e ∈ G.edgeFinset), θ1 e he < θ2 e he)
    (hθ_span : ∀ e (he : e ∈ G.edgeFinset), θ2 e he - θ1 e he < 2 * Real.pi)
    (hends : ∀ e (he : e ∈ G.edgeFinset),
      ∃ u v : Q, e = s(u, v) ∧
        (circ e he).pt (θ1 e he) = u.1 ∧ (circ e he).pt (θ2 e he) = v.1)
    (d : CircData Q G 𝒞 circ θ1 θ2) : CircIntProps d := by
  classical
  rcases d with ⟨I_pts, hI_notQ, ρ, η, N, hρ_pos, hη_pos, hN2, edgeAt, hedgeAt_mem, idxAt,
    εOf, φinOf, φoutOf, β'Of, hsub_no_S, hsub_disj, hsub_end_mem_S, hρ_sep, hρ_rad, hδ_props,
    hnonEnd_far, htrim_far, hh_props, hidxAt_spec, hidxAt_uniq, hinner_spec⟩
  let S_pts : Finset P2 := Q ∪ I_pts
  let angsOf : ∀ e (he : e ∈ G.edgeFinset), List ℝ :=
    fun e he => splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he)
  have hangs_len : ∀ e (he : e ∈ G.edgeFinset), 2 ≤ (angsOf e he).length :=
    fun e he => splitAngles_len I_pts (circ e he) (θ1 e he) (θ2 e he)
  have hang_getD : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r < (angsOf e he).length),
      (angsOf e he).getD r 0 = (angsOf e he)[r]'hr := fun e he r hr => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
  have hang_bounds : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      θ1 e he ≤ (angsOf e he)[r]'(Nat.lt_of_succ_lt hr) ∧
      (angsOf e he)[r]'(Nat.lt_of_succ_lt hr) < (angsOf e he)[r + 1]'hr ∧
      (angsOf e he)[r + 1]'hr ≤ θ2 e he := by
    intro e he r hr
    have hlt := splitAngles_strict I_pts (circ e he) (hθ_lt e he) hr
    have h1 : θ1 e he ≤ (angsOf e he)[r]'(Nat.lt_of_succ_lt hr) := by
      by_cases hr0 : r = 0
      · subst hr0; exact le_of_eq (splitAngles_head I_pts (circ e he) (θ1 e he) (θ2 e he)).symm
      · exact le_of_lt (splitAngles_mem_mid I_pts (circ e he) (by omega) hr).1
    have h2 : (angsOf e he)[r + 1]'hr ≤ θ2 e he := by
      by_cases hlast : r + 1 + 1 = (angsOf e he).length
      · have hget : (angsOf e he)[r + 1]'hr = (angsOf e he)[(angsOf e he).length - 1]'(by omega) := by
          congr 1; omega
        rw [hget]; exact le_of_eq (splitAngles_last I_pts (circ e he) (θ1 e he) (θ2 e he))
      · have hr' : r + 1 + 1 < (angsOf e he).length := by omega
        exact le_of_lt (splitAngles_mem_mid I_pts (circ e he) (by omega) hr').2.1
    exact ⟨h1, hlt, h2⟩
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
  have hρ2_4 : (ρ / 2) ^ 2 = ρ ^ 2 / 4 := by ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let outerIn (w : P2) (e : {e : Sym2 Q // e ∈ G.edgeFinset}) : P2 :=
    (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 - trimDelta (circ e.1 e.2) ρ)
  let outerOut (w : P2) (e : {e : Sym2 Q // e ∈ G.edgeFinset}) : P2 :=
    (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 + trimDelta (circ e.1 e.2) ρ)
  let pinFn (e : Sym2 Q) (he : e ∈ G.edgeFinset) (r : ℕ) : P2 :=
    let w := (circ e he).pt ((angsOf e he).getD r 0)
    annPt w (ρ / 2) (φinOf w ⟨e, he⟩)
  let poutFn (e : Sym2 Q) (he : e ∈ G.edgeFinset) (r : ℕ) : P2 :=
    let w := (circ e he).pt ((angsOf e he).getD r 0)
    annPt w (ρ / 2) (β'Of w ⟨e, he⟩)
  let chains : ∀ e ∈ G.edgeFinset, List P2 := fun e he =>
    arcChain (circ e he) (angsOf e he) (trimDelta (circ e he) ρ) N (pinFn e he) (poutFn e he)

  have hchain_len : ∀ e (he : e ∈ G.edgeFinset),
      (chains e he).length = ((angsOf e he).length - 1) * (N + 3) :=
    fun e he => arcChain_length _ _ _ _ _ _
  have hlen : ∀ e (he : e ∈ G.edgeFinset), 2 ≤ (chains e he).length := by
    intro e he
    rw [hchain_len e he]
    have hl := hangs_len e he
    have h1 : 1 ≤ (angsOf e he).length - 1 := by omega
    have h2 : 5 ≤ N + 3 := by omega
    exact le_trans (by norm_num : 2 ≤ 1 * 5) (Nat.mul_le_mul h1 h2)
  have hends_chain : ∀ e (he : e ∈ G.edgeFinset),
      ∃ u v : Q, e = s(u, v) ∧
        (chains e he).head (by have := hlen e he; intro h; simp [h] at this) = u.1 ∧
        (chains e he).getLast (by have := hlen e he; intro h; simp [h] at this) = v.1 := by
    intro e he
    rcases hends e he with ⟨u, v, heq, hu, hv⟩
    refine ⟨u, v, heq, ?_, ?_⟩
    · rw [List.head_eq_getElem_zero, arcChain_getElem]
      simp only [arcChainPt, ↓reduceIte]
      rw [hang_getD e he 0 (by have := hangs_len e he; omega),
        splitAngles_head, hu]
    · rw [List.getLast_eq_getElem, arcChain_getElem]
      have hle := hlen e he
      have hcl := hchain_len e he
      have hne0 : (chains e he).length - 1 ≠ 0 := by omega
      have hlast_eq : (chains e he).length - 1 + 1 = ((angsOf e he).length - 1) * (N + 3) := by omega
      simp only [arcChainPt, hne0, ↓reduceIte, hlast_eq]
      rw [hang_getD e he ((angsOf e he).length - 1) (by have := hangs_len e he; omega),
        splitAngles_last, hv]
  -- Helper: distance from ANY `w ∈ S_pts` to any point of a trimmed chord on `(e, q)`!
  have htrimmed_ball_prop : ∀ e (he : e ∈ G.edgeFinset) (q : ℕ) (hq : q + 1 < (angsOf e he).length)
      (j : ℕ) (hj : j < N) (p : P2),
      p ∈ closedSeg (trimmedPt (circ e he) ((angsOf e he)[q]'(by omega)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N j)
                    (trimmedPt (circ e he) ((angsOf e he)[q]'(by omega)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N (j + 1)) →
      (∃ p_arc ∈ closedArc (circ e he)
          (((angsOf e he)[q]'(by omega)) + trimDelta (circ e he) ρ)
          (((angsOf e he)[q + 1]'hq) - trimDelta (circ e he) ρ),
        Real.sqrt (distSq2 p p_arc) < η / 3 ∧ Real.sqrt (distSq2 p p_arc) < ρ) ∧
      (∀ w ∈ S_pts,
        p ≠ (circ e he).pt (((angsOf e he)[q]'(by omega)) + trimDelta (circ e he) ρ) →
        p ≠ (circ e he).pt (((angsOf e he)[q + 1]'hq) - trimDelta (circ e he) ρ) →
        ρ ^ 2 < distSq2 p w) := by
    intro e he q hq j hj p hp
    set C := circ e he
    set a := (angsOf e he)[q]'(by omega)
    set b := (angsOf e he)[q + 1]'hq
    set δ := trimDelta C ρ
    set h := (b - a - 2 * δ) / (N : ℝ)
    have hdp := hδ_props e he q hq
    have hhp := hh_props e he q hq
    set θ := a + δ + (j : ℝ) * h
    have hθ_next : a + δ + ((j + 1 : ℕ) : ℝ) * h = θ + h := by push_cast; ring
    have hθ1 : a + δ ≤ θ := by
      dsimp [θ]; have : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) (le_of_lt hhp.1); linarith
    have hθ2 : θ + h ≤ b - δ := by
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show j + 1 ≤ N by omega)
      have hmul : ((j + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hj1 (le_of_lt hhp.1)
      have hNh : (N : ℝ) * h = b - a - 2 * δ := by dsimp [h]; exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
      rw [← hθ_next]; linarith
    have hp' : p ∈ closedSeg (C.pt θ) (C.pt (θ + h)) := by
      have h1 : trimmedPt C a b δ N j = C.pt θ := rfl
      have h2 : trimmedPt C a b δ N (j + 1) = C.pt (θ + h) := by unfold trimmedPt; rw [hθ_next]
      rwa [h1, h2] at hp
    obtain ⟨hdist, hgt_a, hgt_b⟩ := circle2_trimmed_chord_props C hdp.1 hdp.2.1 hdp.2.2.1 hdp.2.2.2.1
      hhp.1 hhp.2.1 hhp.2.2.1 hθ1 hθ2 hp'
    have hp_arc_mem : C.pt θ ∈ closedArc C (a + δ) (b - δ) := ⟨θ, hθ1, by linarith [hhp.1], rfl⟩
    have hsqrt_le : Real.sqrt (distSq2 p (C.pt θ)) ≤ C.radius * h :=
      Real.sqrt_le_iff.mpr ⟨mul_nonneg (le_of_lt C.radius_pos) (le_of_lt hhp.1), hdist⟩
    refine ⟨⟨C.pt θ, hp_arc_mem, lt_of_le_of_lt hsqrt_le hhp.2.2.2.1, lt_of_le_of_lt hsqrt_le hhp.2.2.2.2⟩, ?_⟩
    intro w hw hne_a hne_b
    by_cases hwa : w = C.pt a
    · rw [hwa, ← hdp.2.2.2.2]; exact hgt_a hne_a
    · by_cases hwb : w = C.pt b
      · rw [hwb, ← hdp.2.2.2.2]; exact hgt_b hne_b
      · have hfar := hnonEnd_far e he q hq w hw hwa hwb (C.pt θ)
          ⟨θ, by linarith [hdp.1], by linarith [hdp.1, hhp.1], rfl⟩
        have htri := sqrt_distSq2_triangle (C.pt θ) p w
        have hsym : distSq2 (C.pt θ) p = distSq2 p (C.pt θ) := by unfold distSq2 normSq2 sub2; ring
        have hgt_r : 2 * ρ < Real.sqrt (distSq2 p w) := by rw [hsym] at htri; linarith [hhp.2.2.2.2]
        have hsq := mul_self_lt_mul_self (by positivity) hgt_r
        rw [Real.mul_self_sqrt (distSq2_nonneg _ _)] at hsq
        linarith [hρ2_pos, show (2 * ρ) * (2 * ρ) = 4 * ρ ^ 2 by ring]
  -- Helper: classify every vertex `v = (chains e he)[k]`!
  -- Every vertex is EITHER:
  --  (V0) in `Q` (`k = 0` or `k + 1 = len`)
  --  (V1) on `∂B(w, ρ)` (`rem = 0` or `rem = N`) and in `openArc` of sub-arc `(e, q)`
  --  (V2) strictly outside ALL `B̄(w, ρ)` (`0 < rem < N`) and in `openArc` of sub-arc `(e, q)`
  --  (V3) on `∂B(w, ρ/2)` for `w ∈ I_pts` (`rem = N + 1` or `rem = N + 2`)!
  have htrimmed_endpoints : ∀ e (he : e ∈ G.edgeFinset) (q : ℕ) (hq : q + 1 < (angsOf e he).length),
      trimmedPt (circ e he) ((angsOf e he)[q]'(by omega)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N 0 =
        (circ e he).pt (((angsOf e he)[q]'(by omega)) + trimDelta (circ e he) ρ) ∧
      trimmedPt (circ e he) ((angsOf e he)[q]'(by omega)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N N =
        (circ e he).pt (((angsOf e he)[q + 1]'hq) - trimDelta (circ e he) ρ) := by
    intro e he q hq
    constructor
    · unfold trimmedPt; simp
    · unfold trimmedPt; congr 1
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
      rw [mul_div_cancel₀ _ hNne]; ring
  -- Helper: two balls `B̄(w₁, ρ)` and `B̄(w₂, ρ)` for distinct `w₁, w₂ ∈ S_pts` are disjoint!
  have hballs_disj : ∀ w₁ ∈ S_pts, ∀ w₂ ∈ S_pts, w₁ ≠ w₂ →
      ∀ p : P2, distSq2 p w₁ ≤ ρ ^ 2 → ρ ^ 2 < distSq2 p w₂ := by
    intro w₁ h1 w₂ h2 hne p hp1
    have hsep := hρ_sep w₁ h1 w₂ h2 hne
    have htri := sqrt_distSq2_triangle w₁ p w₂
    have hsym : distSq2 w₁ p = distSq2 p w₁ := by unfold distSq2 normSq2 sub2; ring
    have hp1' : Real.sqrt (distSq2 w₁ p) ≤ ρ := by
      rw [hsym]; exact Real.sqrt_le_iff.mpr ⟨le_of_lt hρ_pos, hp1⟩
    have hgt : 3 * ρ < Real.sqrt (distSq2 p w₂) := by linarith
    have hsq := mul_self_lt_mul_self (by positivity) hgt
    rw [Real.mul_self_sqrt (distSq2_nonneg _ _)] at hsq
    linarith [hρ2_pos, show (3 * ρ) * (3 * ρ) = 9 * ρ ^ 2 by ring]
  -- Helper: classify every vertex `(chains e he)[k]` for `0 < k` and `k + 1 < len` (internal vertices)!
  have hchain_int_cases : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (hk1 : 0 < k) (hk2 : k + 1 < (chains e he).length),
      let q := (k - 1) / (N + 3)
      let rem := (k - 1) % (N + 3)
      ∃ hq : q + 1 < (angsOf e he).length,
      (rem ≤ N ∧
        (chains e he)[k]'(by omega) = trimmedPt (circ e he) ((angsOf e he)[q]'(by omega)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N rem ∧
        (chains e he)[k]'(by omega) ∈ openArc (circ e he) ((angsOf e he)[q]'(by omega)) ((angsOf e he)[q + 1]'hq) ∧
        (rem = 0 → distSq2 ((chains e he)[k]'(by omega)) ((circ e he).pt ((angsOf e he)[q]'(by omega))) = ρ ^ 2) ∧
        (rem = N → distSq2 ((chains e he)[k]'(by omega)) ((circ e he).pt ((angsOf e he)[q + 1]'hq)) = ρ ^ 2) ∧
        (0 < rem → rem < N → ∀ w ∈ S_pts, ρ ^ 2 < distSq2 ((chains e he)[k]'(by omega)) w)) ∨
      (rem = N + 1 ∧ q + 1 + 1 < (angsOf e he).length ∧
        let w := (circ e he).pt ((angsOf e he)[q + 1]'hq)
        w ∈ I_pts ∧ ⟨e, he⟩ ∈ edgeAt w ∧ idxAt w ⟨e, he⟩ = q + 1 ∧
        (chains e he)[k]'(by omega) = annPt w (ρ / 2) (φinOf w ⟨e, he⟩)) ∨
      (rem = N + 2 ∧ q + 1 + 1 < (angsOf e he).length ∧
        let w := (circ e he).pt ((angsOf e he)[q + 1]'hq)
        w ∈ I_pts ∧ ⟨e, he⟩ ∈ edgeAt w ∧ idxAt w ⟨e, he⟩ = q + 1 ∧
        (chains e he)[k]'(by omega) = annPt w (ρ / 2) (β'Of w ⟨e, he⟩)) := by
    intro e he k hk1 hk2
    have hcl := hchain_len e he
    have hm_len := hangs_len e he
    set m := (angsOf e he).length - 1
    set q := (k - 1) / (N + 3)
    set rem := (k - 1) % (N + 3)
    have hdiv : q * (N + 3) + rem = k - 1 := by
      have := Nat.div_add_mod (k - 1) (N + 3); rw [Nat.mul_comm] at this; exact this
    have hrem_lt : rem < N + 3 := Nat.mod_lt _ (by omega)
    have hq_lt_m : q < m := by
      by_contra hge; push Not at hge
      have h1 : m * (N + 3) ≤ q * (N + 3) := Nat.mul_le_mul_right _ hge
      have h2 : k + 1 < m * (N + 3) := by rw [← hcl]; exact hk2
      have h3 : m * (N + 3) ≤ k - 1 := le_trans h1 (Nat.le.intro hdiv)
      omega
    have hq : q + 1 < (angsOf e he).length := by omega
    refine ⟨hq, ?_⟩
    have hpt_eq : (chains e he)[k]'(by omega) =
        if rem ≤ N then trimmedPt (circ e he) ((angsOf e he)[q]'(by omega)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N rem
        else if rem = N + 1 then pinFn e he (q + 1)
        else poutFn e he (q + 1) := by
      rw [arcChain_getElem]
      unfold arcChainPt
      have hk0 : k ≠ 0 := by omega
      have hkl : k + 1 ≠ ((angsOf e he).length - 1) * (N + 3) := ne_of_lt (hcl ▸ hk2)
      simp only [hk0, hkl, ↓reduceIte]
      dsimp only [q, rem]
      rw [hang_getD e he ((k - 1) / (N + 3)) (by omega), hang_getD e he ((k - 1) / (N + 3) + 1) hq]
    by_cases hremN : rem ≤ N
    · left
      rw [ite_eq_left_iff.mpr (fun h => absurd hremN h)] at hpt_eq
      have hdp := hδ_props e he q hq
      have hhp := hh_props e he q hq
      have hmem_o : (chains e he)[k]'(by omega) ∈ openArc (circ e he) ((angsOf e he)[q]'(by omega)) ((angsOf e he)[q + 1]'hq) := by
        rw [hpt_eq]
        set a := (angsOf e he)[q]'(by omega)
        set b := (angsOf e he)[q + 1]'hq
        set δ := trimDelta (circ e he) ρ
        refine ⟨a + δ + (rem : ℝ) * ((b - a - 2 * δ) / (N : ℝ)), ?_, ?_, rfl⟩
        · have : 0 ≤ (rem : ℝ) * ((b - a - 2 * δ) / (N : ℝ)) := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hhp.1)
          linarith [hdp.1]
        · have hle : (rem : ℝ) * ((b - a - 2 * δ) / (N : ℝ)) ≤ (N : ℝ) * ((b - a - 2 * δ) / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hremN) (le_of_lt hhp.1)
          have hNh : (N : ℝ) * ((b - a - 2 * δ) / (N : ℝ)) = b - a - 2 * δ := by exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
          linarith [hdp.1]
      refine ⟨hremN, hpt_eq, hmem_o, ?_, ?_, ?_⟩
      · intro hr0; rw [hpt_eq, hr0, (htrimmed_endpoints e he q hq).1]
        exact (trimDelta_props (circ e he) hρ_pos (hρ_rad _ (hcirc_mem e he))).2.2.2.1 _
      · intro hrN; rw [hpt_eq, hrN, (htrimmed_endpoints e he q hq).2]
        exact (trimDelta_props (circ e he) hρ_pos (hρ_rad _ (hcirc_mem e he))).2.2.2.2 _
      · intro hr0 hrN w hw
        have hp_seg : (chains e he)[k]'(by omega) ∈
            closedSeg (trimmedPt (circ e he) ((angsOf e he)[q]'(by omega)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N rem)
                      (trimmedPt (circ e he) ((angsOf e he)[q]'(by omega)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N (rem + 1)) := by
          rw [hpt_eq]; exact left_mem_closedSeg _ _
        refine (htrimmed_ball_prop e he q hq rem hrN _ hp_seg).2 w hw ?_ ?_
        · rw [hpt_eq]; unfold trimmedPt
          have h1 : (angsOf e he)[q]'(by omega) + trimDelta (circ e he) ρ <
              (angsOf e he)[q]'(by omega) + trimDelta (circ e he) ρ +
              (rem : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) := by
            have : (0 : ℝ) < (rem : ℝ) := by exact_mod_cast hr0
            linarith [mul_pos this hhp.1]
          have h2 : (rem : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) < 2 * Real.pi := by
            have hle : (rem : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) ≤
                (N : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hremN) (le_of_lt hhp.1)
            have hNh : (N : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) =
                (angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ := by
              exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
            obtain ⟨ha, _, hb⟩ := hang_bounds e he q hq
            linarith [hθ_span e he, hdp.1]
          exact ((circ e he).pt_ne_of_lt_two_pi h1 (by linarith)).symm
        · rw [hpt_eq]; unfold trimmedPt
          have h1 : (angsOf e he)[q]'(by omega) + trimDelta (circ e he) ρ +
              (rem : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) <
              (angsOf e he)[q + 1]'hq - trimDelta (circ e he) ρ := by
            have hlt : (rem : ℝ) < (N : ℝ) := by exact_mod_cast hrN
            have hmul : (rem : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) <
                (N : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) :=
              mul_lt_mul_of_pos_right hlt hhp.1
            have hNh : (N : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) =
                (angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ := by
              exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
            linarith
          have h2 : (angsOf e he)[q + 1]'hq - trimDelta (circ e he) ρ -
              ((angsOf e he)[q]'(by omega) + trimDelta (circ e he) ρ +
                (rem : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ))) < 2 * Real.pi := by
            obtain ⟨ha, _, hb⟩ := hang_bounds e he q hq
            have hnn : 0 ≤ (rem : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) :=
              mul_nonneg (Nat.cast_nonneg _) (le_of_lt hhp.1)
            linarith [hθ_span e he, hdp.1]
          exact (circ e he).pt_ne_of_lt_two_pi h1 h2
    · -- `rem = N + 1` or `rem = N + 2`, so `q + 1 < m` (since `k + 1 < m * (N + 3)` and `rem ≥ N + 1`)!
      have hq1_lt : q + 1 + 1 < (angsOf e he).length := by
        by_contra hge
        have hqm : q = m - 1 := by omega
        have hrem_ge : N + 1 ≤ rem := by omega
        have h1 : (m - 1) * (N + 3) + (N + 1) ≤ q * (N + 3) + rem := by
          rw [hqm]; exact Nat.add_le_add_left hrem_ge _
        have h2 : m * (N + 3) = (m - 1) * (N + 3) + (N + 3) := nat_mul_sub_one_add (by omega)
        have h3 : k + 1 < m * (N + 3) := hcl ▸ hk2
        have hk_sub : k - 1 + 2 = k + 1 := by omega
        linarith
      have hwI : (circ e he).pt ((angsOf e he)[q + 1]'hq) ∈ I_pts :=
        (splitAngles_mem_mid I_pts (circ e he) (Nat.succ_pos q) hq1_lt).2.2.1
      obtain ⟨hedge, hidx⟩ := hidxAt_uniq _ hwI ⟨e, he⟩ (q + 1) (Nat.succ_pos q) hq1_lt rfl
      simp only [hremN, ↓reduceIte] at hpt_eq
      by_cases hrem1 : rem = N + 1
      · right; left
        simp only [hrem1, ↓reduceIte] at hpt_eq
        refine ⟨hrem1, hq1_lt, hwI, hedge, hidx, ?_⟩
        rw [hpt_eq]; unfold pinFn; rw [hang_getD e he (q + 1) hq]
      · right; right
        have hrem2 : rem = N + 2 := by omega
        simp only [hrem1, ↓reduceIte] at hpt_eq
        refine ⟨hrem2, hq1_lt, hwI, hedge, hidx, ?_⟩
        rw [hpt_eq]; unfold poutFn; rw [hang_getD e he (q + 1) hq]
  -- Now verify EVERY hypothesis of `polygonal_arrangement_crossing_lemma`!
  -- H1: `hint_notQ` (no internal vertex is in `Q`)
  have hint_notQ : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (_ : 0 < k) (_ : k + 1 < (chains e he).length),
      (chains e he)[k] ∉ Q := by
    intro e he k hk1 hk2 hQ
    obtain ⟨hq, hcase⟩ := hchain_int_cases e he k hk1 hk2
    rcases hcase with ⟨_, _, hmem_o, _, _, _⟩ | ⟨_, _, hwI, _, _, hpt⟩ | ⟨_, _, hwI, _, _, hpt⟩
    · exact hsub_no_S e he _ hq _ (Finset.mem_union_left _ hQ) hmem_o
    · have hsep := hρ_sep _ (Finset.mem_union_right _ hwI) _ (Finset.mem_union_left _ hQ)
        (fun h => hI_notQ _ hwI (h ▸ hQ))
      have hd : distSq2 ((chains e he)[k]'(by omega)) ((circ e he).pt ((angsOf e he)[(k - 1) / (N + 3) + 1]'hq)) = (ρ / 2) ^ 2 := by
        rw [hpt]; exact distSq2_annPt _ _ _
      have hsym : distSq2 ((circ e he).pt ((angsOf e he)[(k - 1) / (N + 3) + 1]'hq)) ((chains e he)[k]'(by omega)) = (ρ / 2) ^ 2 := by
        rw [← hd]; unfold distSq2 normSq2 sub2; ring
      rw [hsym, Real.sqrt_sq (by linarith)] at hsep; linarith
    · have hsep := hρ_sep _ (Finset.mem_union_right _ hwI) _ (Finset.mem_union_left _ hQ)
        (fun h => hI_notQ _ hwI (h ▸ hQ))
      have hd : distSq2 ((chains e he)[k]'(by omega)) ((circ e he).pt ((angsOf e he)[(k - 1) / (N + 3) + 1]'hq)) = (ρ / 2) ^ 2 := by
        rw [hpt]; exact distSq2_annPt _ _ _
      have hsym : distSq2 ((circ e he).pt ((angsOf e he)[(k - 1) / (N + 3) + 1]'hq)) ((chains e he)[k]'(by omega)) = (ρ / 2) ^ 2 := by
        rw [← hd]; unfold distSq2 normSq2 sub2; ring
      rw [hsym, Real.sqrt_sq (by linarith)] at hsep; linarith
  -- H2: `hint_inj` (all internal vertices across all edges are pairwise distinct!)
  have hint_inj : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (k₁ k₂ : ℕ) (_ : 0 < k₁) (_ : k₁ + 1 < (chains e₁ h1).length)
      (_ : 0 < k₂) (_ : k₂ + 1 < (chains e₂ h2).length),
      (chains e₁ h1)[k₁] = (chains e₂ h2)[k₂] → e₁ = e₂ ∧ k₁ = k₂ := by
    intro e₁ h1 e₂ h2 k₁ k₂ hk1a hk1b hk2a hk2b heq
    obtain ⟨hq1, hc1⟩ := hchain_int_cases e₁ h1 k₁ hk1a hk1b
    obtain ⟨hq2, hc2⟩ := hchain_int_cases e₂ h2 k₂ hk2a hk2b
    set q₁ := (k₁ - 1) / (N + 3); set rem₁ := (k₁ - 1) % (N + 3)
    set q₂ := (k₂ - 1) / (N + 3); set rem₂ := (k₂ - 1) % (N + 3)
    have hdiv1 : q₁ * (N + 3) + rem₁ = k₁ - 1 := by
      have := Nat.div_add_mod (k₁ - 1) (N + 3); rw [Nat.mul_comm] at this; exact this
    have hdiv2 : q₂ * (N + 3) + rem₂ = k₂ - 1 := by
      have := Nat.div_add_mod (k₂ - 1) (N + 3); rw [Nat.mul_comm] at this; exact this
    -- Helper: a point on `∂B(w, ρ/2)` (`w ∈ I_pts`) cannot equal a `trimmedPt` (which has `distSq ≥ ρ²` from every `w' ∈ S_pts`)!
    have htrim_ge_rho : ∀ e (he : e ∈ G.edgeFinset) (q : ℕ) (hq : q + 1 < (angsOf e he).length)
        (rem : ℕ) (hrem : rem ≤ N) (w : P2), w ∈ S_pts →
        ρ ^ 2 ≤ distSq2 (trimmedPt (circ e he) ((angsOf e he)[q]'(by omega)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N rem) w := by
      intro e he q hq rem hrem w hw
      by_cases hr0 : rem = 0
      · subst rem; rw [(htrimmed_endpoints e he q hq).1]
        have htp := (trimDelta_props (circ e he) hρ_pos (hρ_rad _ (hcirc_mem e he))).2.2.2.1 ((angsOf e he)[q]'(by omega))
        by_cases hweq : w = (circ e he).pt ((angsOf e he)[q]'(by omega))
        · rw [hweq, htp]
        · exact le_of_lt (hballs_disj _ (hsub_end_mem_S e he q (Nat.lt_of_succ_lt hq)) w hw (Ne.symm hweq) _ (le_of_eq htp))
      · by_cases hrN : rem = N
        · subst rem; rw [(htrimmed_endpoints e he q hq).2]
          have htp := (trimDelta_props (circ e he) hρ_pos (hρ_rad _ (hcirc_mem e he))).2.2.2.2 ((angsOf e he)[q + 1]'hq)
          by_cases hweq : w = (circ e he).pt ((angsOf e he)[q + 1]'hq)
          · rw [hweq, htp]
          · exact le_of_lt (hballs_disj _ (hsub_end_mem_S e he (q + 1) hq) w hw (Ne.symm hweq) _ (le_of_eq htp))
        · have hseg := left_mem_closedSeg
            (trimmedPt (circ e he) ((angsOf e he)[q]'(by omega)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N rem)
            (trimmedPt (circ e he) ((angsOf e he)[q]'(by omega)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N (rem + 1))
          have hdp := hδ_props e he q hq
          have hhp := hh_props e he q hq
          refine le_of_lt ((htrimmed_ball_prop e he q hq rem (by omega) _ hseg).2 w hw ?_ ?_)
          · unfold trimmedPt
            have h1' : (angsOf e he)[q]'(by omega) + trimDelta (circ e he) ρ <
                (angsOf e he)[q]'(by omega) + trimDelta (circ e he) ρ +
                (rem : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) := by
              have : (0 : ℝ) < (rem : ℝ) := by exact_mod_cast (show 0 < rem by omega)
              linarith [mul_pos this hhp.1]
            have h2' : (rem : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) < 2 * Real.pi := by
              have hle : (rem : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) ≤
                  (N : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hrem) (le_of_lt hhp.1)
              have hNh : (N : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) =
                  (angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ := by exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
              obtain ⟨ha, _, hb⟩ := hang_bounds e he q hq
              linarith [hθ_span e he, hdp.1]
            exact ((circ e he).pt_ne_of_lt_two_pi h1' (by linarith)).symm
          · unfold trimmedPt
            have h1' : (angsOf e he)[q]'(by omega) + trimDelta (circ e he) ρ +
                (rem : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) <
                (angsOf e he)[q + 1]'hq - trimDelta (circ e he) ρ := by
              have hlt : (rem : ℝ) < (N : ℝ) := by exact_mod_cast (show rem < N by omega)
              have hmul := mul_lt_mul_of_pos_right hlt hhp.1
              have hNh : (N : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) =
                  (angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ := by exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
              linarith
            have h2' : (angsOf e he)[q + 1]'hq - trimDelta (circ e he) ρ -
                ((angsOf e he)[q]'(by omega) + trimDelta (circ e he) ρ +
                  (rem : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ))) < 2 * Real.pi := by
              obtain ⟨ha, _, hb⟩ := hang_bounds e he q hq
              have hnn : 0 ≤ (rem : ℝ) * (((angsOf e he)[q + 1]'hq - (angsOf e he)[q]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt hhp.1)
              linarith [hθ_span e he, hdp.1]
            exact (circ e he).pt_ne_of_lt_two_pi h1' h2'
    -- Helper: two `annPt`s at `w₁, w₂ ∈ I_pts` with radius `ρ/2` being equal forces `w₁ = w₂`!
    have hann_same_w : ∀ w₁ ∈ I_pts, ∀ w₂ ∈ I_pts, ∀ φ₁ φ₂ : ℝ,
        annPt w₁ (ρ / 2) φ₁ = annPt w₂ (ρ / 2) φ₂ → w₁ = w₂ := by
      intro w₁ hw1 w₂ hw2 φ₁ φ₂ h
      by_contra hne
      have hd1 : distSq2 (annPt w₁ (ρ / 2) φ₁) w₁ ≤ ρ ^ 2 := by
        rw [distSq2_annPt]; linarith [hρ2_pos, hρ2_4]
      have hd2 := hballs_disj w₁ (Finset.mem_union_right _ hw1) w₂ (Finset.mem_union_right _ hw2) hne _ hd1
      rw [h, distSq2_annPt] at hd2; linarith [hρ2_pos, hρ2_4]
    -- Helper: two `annPt`s at the SAME `w ∈ I_pts` with separated cones cannot be equal!
    have hann_ne_cone : ∀ w (hw : w ∈ I_pts) (γ₁ γ₂ φ₁ φ₂ : ℝ),
        |φ₁ - γ₁| < εOf w → |φ₂ - γ₂| < εOf w →
        Real.cos (γ₁ - γ₂) ≤ Real.cos (2 * εOf w) →
        annPt w (ρ / 2) φ₁ ≠ annPt w (ρ / 2) φ₂ := by
      intro w hw γ₁ γ₂ φ₁ φ₂ ha hb hsep h
      have hsp := hinner_spec w hw
      have hdisj := closedSeg_annulus_disjoint (w := w) (r₁ := ρ / 2) (r₂ := ρ / 2)
        (by linarith) (by linarith) hsp.1 (by linarith [hsp.2.1, Real.pi_pos]) ha ha hb hb hsep
      exact Set.disjoint_left.mp hdisj (left_mem_closedSeg _ _) (h ▸ left_mem_closedSeg _ _)
    rcases hc1 with ⟨hrem1, hpt1, ho1, _, _, _⟩ | ⟨hrem1, _, hw1, he1, hidx1, hpt1⟩ | ⟨hrem1, _, hw1, he1, hidx1, hpt1⟩
    · rcases hc2 with ⟨hrem2, hpt2, ho2, _, _, _⟩ | ⟨_, _, hw2, _, _, hpt2⟩ | ⟨_, _, hw2, _, _, hpt2⟩
      · -- Both are `trimmedPt`s! By `hsub_disj`, `(e₁, q₁) = (e₂, q₂)`, then `rem₁ = rem₂` by angle injectivity!
        have heq_sub : e₁ = e₂ ∧ q₁ = q₂ := by
          by_contra hne
          have hor : e₁ ≠ e₂ ∨ q₁ ≠ q₂ := by by_contra h; push Not at h; exact hne h
          exact Set.disjoint_left.mp (hsub_disj e₁ h1 q₁ hq1 e₂ h2 q₂ hq2 hor) ho1 (heq ▸ ho2)
        rcases heq_sub with ⟨rfl, hqq⟩
        have hrem_eq : rem₁ = rem₂ := by
          rw [hpt1, hpt2] at heq
          have ha_eq : (angsOf e₁ h1)[q₁]'(by omega) = (angsOf e₁ h1)[q₂]'(by omega) := by congr 1
          have hb_eq : (angsOf e₁ h1)[q₁ + 1]'hq1 = (angsOf e₁ h1)[q₂ + 1]'hq2 := by congr 1; omega
          rw [ha_eq, hb_eq] at heq
          have hhp := hh_props e₁ h1 q₂ hq2
          have hdp := hδ_props e₁ h1 q₂ hq2
          obtain ⟨ha, _, hb⟩ := hang_bounds e₁ h1 q₂ hq2
          by_contra hne_r
          unfold trimmedPt at heq
          rcases lt_or_gt_of_ne hne_r with hlt | hgt
          · have hlt_r : (rem₁ : ℝ) < (rem₂ : ℝ) := by exact_mod_cast hlt
            have h1' : (angsOf e₁ h1)[q₂]'(by omega) + trimDelta (circ e₁ h1) ρ +
                (rem₁ : ℝ) * (((angsOf e₁ h1)[q₂ + 1]'hq2 - (angsOf e₁ h1)[q₂]'(by omega) - 2 * trimDelta (circ e₁ h1) ρ) / (N : ℝ)) <
                (angsOf e₁ h1)[q₂]'(by omega) + trimDelta (circ e₁ h1) ρ +
                (rem₂ : ℝ) * (((angsOf e₁ h1)[q₂ + 1]'hq2 - (angsOf e₁ h1)[q₂]'(by omega) - 2 * trimDelta (circ e₁ h1) ρ) / (N : ℝ)) := by
              linarith [mul_lt_mul_of_pos_right (show (rem₁ : ℝ) < (rem₂ : ℝ) by exact_mod_cast hlt) hhp.1]
            have h2' : ((rem₂ : ℝ) - (rem₁ : ℝ)) * (((angsOf e₁ h1)[q₂ + 1]'hq2 - (angsOf e₁ h1)[q₂]'(by omega) - 2 * trimDelta (circ e₁ h1) ρ) / (N : ℝ)) < 2 * Real.pi := by
              have hle : ((rem₂ : ℝ) - (rem₁ : ℝ)) ≤ (N : ℝ) := by
                have : (rem₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrem2
                linarith [Nat.cast_nonneg (α := ℝ) rem₁]
              have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hhp.1)
              have hNh : (N : ℝ) * (((angsOf e₁ h1)[q₂ + 1]'hq2 - (angsOf e₁ h1)[q₂]'(by omega) - 2 * trimDelta (circ e₁ h1) ρ) / (N : ℝ)) =
                  (angsOf e₁ h1)[q₂ + 1]'hq2 - (angsOf e₁ h1)[q₂]'(by omega) - 2 * trimDelta (circ e₁ h1) ρ := by exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
              linarith [hθ_span e₁ h1, hdp.1]
            exact (circ e₁ h1).pt_ne_of_lt_two_pi h1' (by linarith) heq
          · have hgt_r : (rem₂ : ℝ) < (rem₁ : ℝ) := by exact_mod_cast hgt
            have h1' : (angsOf e₁ h1)[q₂]'(by omega) + trimDelta (circ e₁ h1) ρ +
                (rem₂ : ℝ) * (((angsOf e₁ h1)[q₂ + 1]'hq2 - (angsOf e₁ h1)[q₂]'(by omega) - 2 * trimDelta (circ e₁ h1) ρ) / (N : ℝ)) <
                (angsOf e₁ h1)[q₂]'(by omega) + trimDelta (circ e₁ h1) ρ +
                (rem₁ : ℝ) * (((angsOf e₁ h1)[q₂ + 1]'hq2 - (angsOf e₁ h1)[q₂]'(by omega) - 2 * trimDelta (circ e₁ h1) ρ) / (N : ℝ)) := by
              linarith [mul_lt_mul_of_pos_right (show (rem₂ : ℝ) < (rem₁ : ℝ) by exact_mod_cast hgt) hhp.1]
            have h2' : ((rem₁ : ℝ) - (rem₂ : ℝ)) * (((angsOf e₁ h1)[q₂ + 1]'hq2 - (angsOf e₁ h1)[q₂]'(by omega) - 2 * trimDelta (circ e₁ h1) ρ) / (N : ℝ)) < 2 * Real.pi := by
              have hle : ((rem₁ : ℝ) - (rem₂ : ℝ)) ≤ (N : ℝ) := by
                have : (rem₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrem1
                linarith [Nat.cast_nonneg (α := ℝ) rem₂]
              have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hhp.1)
              have hNh : (N : ℝ) * (((angsOf e₁ h1)[q₂ + 1]'hq2 - (angsOf e₁ h1)[q₂]'(by omega) - 2 * trimDelta (circ e₁ h1) ρ) / (N : ℝ)) =
                  (angsOf e₁ h1)[q₂ + 1]'hq2 - (angsOf e₁ h1)[q₂]'(by omega) - 2 * trimDelta (circ e₁ h1) ρ := by exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
              linarith [hθ_span e₁ h1, hdp.1]
            exact (circ e₁ h1).pt_ne_of_lt_two_pi h1' (by linarith) heq.symm
        have hk_sub_eq : k₁ - 1 = k₂ - 1 := by rw [← hdiv1, ← hdiv2, hqq, hrem_eq]
        exact ⟨rfl, by omega⟩
      · exfalso
        have hd := htrim_ge_rho e₁ h1 q₁ hq1 rem₁ hrem1 _ (Finset.mem_union_right _ hw2)
        rw [← hpt1, heq, hpt2, distSq2_annPt] at hd; linarith [hρ2_pos, hρ2_4]
      · exfalso
        have hd := htrim_ge_rho e₁ h1 q₁ hq1 rem₁ hrem1 _ (Finset.mem_union_right _ hw2)
        rw [← hpt1, heq, hpt2, distSq2_annPt] at hd; linarith [hρ2_pos, hρ2_4]
    · rcases hc2 with ⟨hrem2, hpt2, _, _, _, _⟩ | ⟨hrem2, _, hw2, he2, hidx2, hpt2⟩ | ⟨_, _, hw2, he2, _, hpt2⟩
      · exfalso
        have hd := htrim_ge_rho e₂ h2 q₂ hq2 rem₂ hrem2 _ (Finset.mem_union_right _ hw1)
        rw [← hpt2, ← heq, hpt1, distSq2_annPt] at hd; linarith [hρ2_pos, hρ2_4]
      · have hweq := hann_same_w _ hw1 _ hw2 _ _ (hpt1.symm.trans (heq.trans hpt2))
        have hsp := hinner_spec _ hw1
        have he_eq : (⟨e₁, h1⟩ : {e : Sym2 Q // e ∈ G.edgeFinset}) = ⟨e₂, h2⟩ := by
          by_contra hne
          rw [hpt1, hpt2, ← hweq] at heq
          exact hann_ne_cone _ hw1 _ _ _ _ (by simp [hsp.1]) (by simp [hsp.1])
            (hsp.2.2.2.1 _ he1 _ (hweq ▸ he2) hne).1 heq
        have he12 : e₁ = e₂ := congrArg Subtype.val he_eq
        subst he12
        have hqq : q₁ = q₂ := by
          have : q₁ + 1 = q₂ + 1 := hidx1.symm.trans (by rw [hweq]; exact hidx2)
          omega
        have hk_sub_eq : k₁ - 1 = k₂ - 1 := by rw [← hdiv1, ← hdiv2, hqq, hrem1, hrem2]
        exact ⟨rfl, by omega⟩
      · exfalso
        have hweq := hann_same_w _ hw1 _ hw2 _ _ (hpt1.symm.trans (heq.trans hpt2))
        have hsp := hinner_spec _ hw1
        rw [hpt1, hpt2, ← hweq] at heq
        exact hann_ne_cone _ hw1 _ _ _ _ (by rw [sub_self, abs_zero]; exact hsp.1)
          (hsp.2.2.1 _ (hweq ▸ he2)).2.2 (hsp.2.2.2.2.1 _ he1 _ (hweq ▸ he2)) heq
    · rcases hc2 with ⟨hrem2, hpt2, _, _, _, _⟩ | ⟨_, _, hw2, he2, _, hpt2⟩ | ⟨hrem2, _, hw2, he2, hidx2, hpt2⟩
      · exfalso
        have hd := htrim_ge_rho e₂ h2 q₂ hq2 rem₂ hrem2 _ (Finset.mem_union_right _ hw1)
        rw [← hpt2, ← heq, hpt1, distSq2_annPt] at hd; linarith [hρ2_pos, hρ2_4]
      · exfalso
        have hweq := hann_same_w _ hw1 _ hw2 _ _ (hpt1.symm.trans (heq.trans hpt2))
        have hsp := hinner_spec _ hw1
        rw [hpt1, hpt2, ← hweq] at heq
        exact hann_ne_cone _ hw1 _ _ _ _ (by rw [sub_self, abs_zero]; exact hsp.1)
          (hsp.2.2.1 _ he1).2.2 (hsp.2.2.2.2.1 _ (hweq ▸ he2) _ he1) heq.symm
      · have hweq := hann_same_w _ hw1 _ hw2 _ _ (hpt1.symm.trans (heq.trans hpt2))
        have hsp := hinner_spec _ hw1
        have he_eq : (⟨e₁, h1⟩ : {e : Sym2 Q // e ∈ G.edgeFinset}) = ⟨e₂, h2⟩ := by
          by_contra hne
          rw [hpt1, hpt2, ← hweq] at heq
          exact hann_ne_cone _ hw1 _ _ _ _ (hsp.2.2.1 _ he1).2.2
            (hsp.2.2.1 _ (hweq ▸ he2)).2.2 (hsp.2.2.2.1 _ he1 _ (hweq ▸ he2) hne).2 heq
        have he12 : e₁ = e₂ := congrArg Subtype.val he_eq
        subst he12
        have hqq : q₁ = q₂ := by
          have : q₁ + 1 = q₂ + 1 := hidx1.symm.trans (by rw [hweq]; exact hidx2)
          omega
        have hk_sub_eq : k₁ - 1 = k₂ - 1 := by rw [← hdiv1, ← hdiv2, hqq, hrem1, hrem2]
        exact ⟨rfl, by omega⟩
  -- H3: Segment classifier — EVERY segment `k` (`k + 1 < len`) of `chains e he` falls into ONE of 4 spatial regions:
  --  (S_rad) Radial in `B(w, ρ)` for `w ∈ Q` (`k = 0` or `k + 2 = len`): openSeg inside `0 < d²(p, w) < ρ²`
  --  (S_trim) Trimmed chord on sub-arc `(e, q)` (`rem < N`): openSeg strictly outside ALL `B̄(w, ρ)` (`w ∈ S_pts`)
  --  (S_ann) Annulus segment in `B(w, ρ) \ B̄(w, ρ/2)` for `w ∈ I_pts` (`rem = N` or `rem = N + 2`)
  --  (S_chord) Inner perturbed chord in `B(w, ρ/2)` for `w ∈ I_pts` (`rem = N + 1`)!
  exact ⟨hchain_len, hlen, hends_chain, htrimmed_ball_prop, htrimmed_endpoints, hballs_disj,
    hchain_int_cases, hint_notQ, hint_inj⟩

set_option maxHeartbeats 800000 in
private lemma circ_mk_seg_class {Q : Finset P2} {G : SimpleGraph Q} [DecidableRel G.Adj]
    {𝒞 : Finset Circle2}
    {circ : ∀ e ∈ G.edgeFinset, Circle2}
    (hcirc_mem : ∀ e (he : e ∈ G.edgeFinset), circ e he ∈ 𝒞)
    {θ1 θ2 : ∀ e ∈ G.edgeFinset, ℝ}
    (hθ_lt : ∀ e (he : e ∈ G.edgeFinset), θ1 e he < θ2 e he)
    (_hθ_span : ∀ e (he : e ∈ G.edgeFinset), θ2 e he - θ1 e he < 2 * Real.pi)
    (hends : ∀ e (he : e ∈ G.edgeFinset),
      ∃ u v : Q, e = s(u, v) ∧
        (circ e he).pt (θ1 e he) = u.1 ∧ (circ e he).pt (θ2 e he) = v.1)
    (d : CircData Q G 𝒞 circ θ1 θ2) (hi : CircIntProps d) : CircSegClass d := by
  classical
  rcases d with ⟨I_pts, hI_notQ, ρ, η, N, hρ_pos, hη_pos, hN2, edgeAt, hedgeAt_mem, idxAt,
    εOf, φinOf, φoutOf, β'Of, hsub_no_S, hsub_disj, hsub_end_mem_S, hρ_sep, hρ_rad, hδ_props,
    hnonEnd_far, htrim_far, hh_props, hidxAt_spec, hidxAt_uniq, hinner_spec⟩
  let S_pts : Finset P2 := Q ∪ I_pts
  let angsOf : ∀ e (he : e ∈ G.edgeFinset), List ℝ :=
    fun e he => splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he)
  have hangs_len : ∀ e (he : e ∈ G.edgeFinset), 2 ≤ (angsOf e he).length :=
    fun e he => splitAngles_len I_pts (circ e he) (θ1 e he) (θ2 e he)
  have hang_getD : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r < (angsOf e he).length),
      (angsOf e he).getD r 0 = (angsOf e he)[r]'hr := fun e he r hr => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
  have hang_bounds : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      θ1 e he ≤ (angsOf e he)[r]'(Nat.lt_of_succ_lt hr) ∧
      (angsOf e he)[r]'(Nat.lt_of_succ_lt hr) < (angsOf e he)[r + 1]'hr ∧
      (angsOf e he)[r + 1]'hr ≤ θ2 e he := by
    intro e he r hr
    have hlt := splitAngles_strict I_pts (circ e he) (hθ_lt e he) hr
    have h1 : θ1 e he ≤ (angsOf e he)[r]'(Nat.lt_of_succ_lt hr) := by
      by_cases hr0 : r = 0
      · subst hr0; exact le_of_eq (splitAngles_head I_pts (circ e he) (θ1 e he) (θ2 e he)).symm
      · exact le_of_lt (splitAngles_mem_mid I_pts (circ e he) (by omega) hr).1
    have h2 : (angsOf e he)[r + 1]'hr ≤ θ2 e he := by
      by_cases hlast : r + 1 + 1 = (angsOf e he).length
      · have hget : (angsOf e he)[r + 1]'hr = (angsOf e he)[(angsOf e he).length - 1]'(by omega) := by
          congr 1; omega
        rw [hget]; exact le_of_eq (splitAngles_last I_pts (circ e he) (θ1 e he) (θ2 e he))
      · have hr' : r + 1 + 1 < (angsOf e he).length := by omega
        exact le_of_lt (splitAngles_mem_mid I_pts (circ e he) (by omega) hr').2.1
    exact ⟨h1, hlt, h2⟩
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
  have hρ2_4 : (ρ / 2) ^ 2 = ρ ^ 2 / 4 := by ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let outerIn (w : P2) (e : {e : Sym2 Q // e ∈ G.edgeFinset}) : P2 :=
    (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 - trimDelta (circ e.1 e.2) ρ)
  let outerOut (w : P2) (e : {e : Sym2 Q // e ∈ G.edgeFinset}) : P2 :=
    (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 + trimDelta (circ e.1 e.2) ρ)
  let pinFn (e : Sym2 Q) (he : e ∈ G.edgeFinset) (r : ℕ) : P2 :=
    let w := (circ e he).pt ((angsOf e he).getD r 0)
    annPt w (ρ / 2) (φinOf w ⟨e, he⟩)
  let poutFn (e : Sym2 Q) (he : e ∈ G.edgeFinset) (r : ℕ) : P2 :=
    let w := (circ e he).pt ((angsOf e he).getD r 0)
    annPt w (ρ / 2) (β'Of w ⟨e, he⟩)
  let chains : ∀ e ∈ G.edgeFinset, List P2 := fun e he =>
    arcChain (circ e he) (angsOf e he) (trimDelta (circ e he) ρ) N (pinFn e he) (poutFn e he)
  have hδ_props : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      let C := circ e he
      let δ := trimDelta C ρ
      let a := (angsOf e he)[r]'(Nat.lt_of_succ_lt hr)
      let b := (angsOf e he)[r + 1]'hr
      0 < δ ∧ δ < Real.pi / 6 ∧ 4 * δ < b - a ∧ 4 * δ < 2 * Real.pi - (b - a) ∧
      4 * C.radius ^ 2 * Real.sin (δ / 2) ^ 2 = ρ ^ 2 := hδ_props
  have hh_props : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      let C := circ e he
      let δ := trimDelta C ρ
      let a := (angsOf e he)[r]'(Nat.lt_of_succ_lt hr)
      let b := (angsOf e he)[r + 1]'hr
      let h := (b - a - 2 * δ) / (N : ℝ)
      0 < h ∧ h < Real.pi / 3 ∧ h < 2 * (Real.sin (3 * δ / 2) - Real.sin (δ / 2)) ∧
      C.radius * h < η / 3 ∧ C.radius * h < ρ := hh_props
  have hinner_spec : ∀ w (_ : w ∈ I_pts),
      0 < εOf w ∧ εOf w ≤ Real.pi / 6 ∧
      (∀ e ∈ edgeAt w,
        annPt w ρ (φinOf w e) = (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 - trimDelta (circ e.1 e.2) ρ) ∧
        annPt w ρ (φoutOf w e) = (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 + trimDelta (circ e.1 e.2) ρ) ∧
        |β'Of w e - φoutOf w e| < εOf w) ∧
      (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, e₁ ≠ e₂ →
        Real.cos (φinOf w e₁ - φinOf w e₂) ≤ Real.cos (2 * εOf w) ∧
        Real.cos (φoutOf w e₁ - φoutOf w e₂) ≤ Real.cos (2 * εOf w)) ∧
      (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w,
        Real.cos (φinOf w e₁ - φoutOf w e₂) ≤ Real.cos (2 * εOf w)) ∧
      (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, ∀ e₃ ∈ edgeAt w, ∀ p : P2,
        p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₁)) (annPt w (ρ / 2) (β'Of w e₁)) →
        p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₂)) (annPt w (ρ / 2) (β'Of w e₂)) →
        p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₃)) (annPt w (ρ / 2) (β'Of w e₃)) →
        e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃) := hinner_spec
  have hchain_len : ∀ e (he : e ∈ G.edgeFinset), (chains e he).length = ((angsOf e he).length - 1) * (N + 3) := hi.hchain_len
  have hlen : ∀ e (he : e ∈ G.edgeFinset), 2 ≤ (chains e he).length := hi.hlen
  have hends_chain : ∀ e (he : e ∈ G.edgeFinset),
      ∃ u v : Q, e = s(u, v) ∧
        (chains e he).head (by have := hlen e he; intro h; simp [h] at this) = u.1 ∧
        (chains e he).getLast (by have := hlen e he; intro h; simp [h] at this) = v.1 := hi.hends_chain
  have htrimmed_ball_prop : ∀ e (he : e ∈ G.edgeFinset) (q : ℕ) (hq : q + 1 < (angsOf e he).length)
      (j : ℕ) (_ : j < N) (p : P2),
      p ∈ closedSeg (trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N j)
                    (trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N (j + 1)) →
      (∃ p_arc ∈ closedArc (circ e he)
          (((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) + trimDelta (circ e he) ρ)
          (((angsOf e he)[q + 1]'hq) - trimDelta (circ e he) ρ),
        Real.sqrt (distSq2 p p_arc) < η / 3 ∧ Real.sqrt (distSq2 p p_arc) < ρ) ∧
      (∀ w ∈ Q ∪ I_pts,
        p ≠ (circ e he).pt (((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) + trimDelta (circ e he) ρ) →
        p ≠ (circ e he).pt (((angsOf e he)[q + 1]'hq) - trimDelta (circ e he) ρ) →
        ρ ^ 2 < distSq2 p w) := hi.htrimmed_ball_prop
  have htrimmed_endpoints : ∀ e (he : e ∈ G.edgeFinset) (q : ℕ) (hq : q + 1 < (angsOf e he).length),
      trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N 0 =
        (circ e he).pt (((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) + trimDelta (circ e he) ρ) ∧
      trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N N =
        (circ e he).pt (((angsOf e he)[q + 1]'hq) - trimDelta (circ e he) ρ) := hi.htrimmed_endpoints
  have hballs_disj : ∀ w₁ ∈ Q ∪ I_pts, ∀ w₂ ∈ Q ∪ I_pts, w₁ ≠ w₂ →
      ∀ p : P2, distSq2 p w₁ ≤ ρ ^ 2 → ρ ^ 2 < distSq2 p w₂ := hi.hballs_disj
  have hchain_int_cases : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (_ : 0 < k) (hk2 : k + 1 < (chains e he).length),
      let q := (k - 1) / (N + 3)
      let rem := (k - 1) % (N + 3)
      ∃ hq : q + 1 < (angsOf e he).length,
      (rem ≤ N ∧
        (chains e he)[k]'(Nat.lt_of_succ_lt hk2) = trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N rem ∧
        (chains e he)[k]'(Nat.lt_of_succ_lt hk2) ∈ openArc (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) ∧
        (rem = 0 → distSq2 ((chains e he)[k]'(Nat.lt_of_succ_lt hk2)) ((circ e he).pt ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq))) = ρ ^ 2) ∧
        (rem = N → distSq2 ((chains e he)[k]'(Nat.lt_of_succ_lt hk2)) ((circ e he).pt ((angsOf e he)[q + 1]'hq)) = ρ ^ 2) ∧
        (0 < rem → rem < N → ∀ w ∈ Q ∪ I_pts, ρ ^ 2 < distSq2 ((chains e he)[k]'(Nat.lt_of_succ_lt hk2)) w)) ∨
      (rem = N + 1 ∧ q + 1 + 1 < (angsOf e he).length ∧
        let w := (circ e he).pt ((angsOf e he)[q + 1]'hq)
        w ∈ I_pts ∧ ⟨e, he⟩ ∈ edgeAt w ∧ idxAt w ⟨e, he⟩ = q + 1 ∧
        (chains e he)[k]'(Nat.lt_of_succ_lt hk2) = annPt w (ρ / 2) (φinOf w ⟨e, he⟩)) ∨
      (rem = N + 2 ∧ q + 1 + 1 < (angsOf e he).length ∧
        let w := (circ e he).pt ((angsOf e he)[q + 1]'hq)
        w ∈ I_pts ∧ ⟨e, he⟩ ∈ edgeAt w ∧ idxAt w ⟨e, he⟩ = q + 1 ∧
        (chains e he)[k]'(Nat.lt_of_succ_lt hk2) = annPt w (ρ / 2) (β'Of w ⟨e, he⟩)) := hi.hchain_int_cases
  have hint_notQ : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (_ : 0 < k) (hk2 : k + 1 < (chains e he).length),
      (chains e he)[k]'(Nat.lt_of_succ_lt hk2) ∉ Q := hi.hint_notQ
  have hint_inj : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (k₁ k₂ : ℕ) (_ : 0 < k₁) (hk1 : k₁ + 1 < (chains e₁ h1).length)
      (_ : 0 < k₂) (hk2 : k₂ + 1 < (chains e₂ h2).length),
      (chains e₁ h1)[k₁]'(Nat.lt_of_succ_lt hk1) = (chains e₂ h2)[k₂]'(Nat.lt_of_succ_lt hk2) → e₁ = e₂ ∧ k₁ = k₂ := hi.hint_inj

  have hseg_class : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (hk : k + 1 < (chains e he).length),
      let a := (chains e he)[k]'(by omega)
      let b := (chains e he)[k + 1]'hk
      (a ≠ b) ∧
      ((∃ w ∈ Q, ∃ u : P2, distSq2 u w = ρ ^ 2 ∧ openSeg a b = openSeg w u ∧
          (k = 0 ∧ w = (circ e he).pt (θ1 e he) ∧ u = (circ e he).pt (θ1 e he + trimDelta (circ e he) ρ) ∨
           k + 2 = (chains e he).length ∧ w = (circ e he).pt (θ2 e he) ∧ u = (circ e he).pt (θ2 e he - trimDelta (circ e he) ρ))) ∨
       (∃ q, ∃ hq : q + 1 < (angsOf e he).length, ∃ j, j < N ∧
          0 < k ∧ k + 2 < (chains e he).length ∧ q = (k - 1) / (N + 3) ∧ j = (k - 1) % (N + 3) ∧
          a = trimmedPt (circ e he) ((angsOf e he)[q]'(by omega)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N j ∧
          b = trimmedPt (circ e he) ((angsOf e he)[q]'(by omega)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N (j + 1)) ∨
       (∃ w ∈ I_pts, ∃ hmem : ⟨e, he⟩ ∈ edgeAt w, ∃ γ φ₁ φ₂ : ℝ,
          |φ₁ - γ| < εOf w ∧ |φ₂ - γ| < εOf w ∧
          (1 : ℝ) / 2 < Real.cos (φ₁ - φ₂) ∧
          openSeg a b = openSeg (annPt w ρ φ₁) (annPt w (ρ / 2) φ₂) ∧
          ((k - 1) % (N + 3) = N ∧ (k - 1) / (N + 3) + 1 = idxAt w ⟨e, he⟩ ∧ γ = φinOf w ⟨e, he⟩ ∨
           (k - 1) % (N + 3) = N + 2 ∧ (k - 1) / (N + 3) + 1 = idxAt w ⟨e, he⟩ ∧ γ = φoutOf w ⟨e, he⟩)) ∨
       (∃ w ∈ I_pts, ∃ hmem : ⟨e, he⟩ ∈ edgeAt w,
          (k - 1) % (N + 3) = N + 1 ∧ (k - 1) / (N + 3) + 1 = idxAt w ⟨e, he⟩ ∧
          a = annPt w (ρ / 2) (φinOf w ⟨e, he⟩) ∧ b = annPt w (ρ / 2) (β'Of w ⟨e, he⟩))) := by
    intro e he k hk
    have hcl := hchain_len e he
    have hlen_a := hangs_len e he
    by_cases hk0 : k = 0
    · subst hk0
      have ha : (chains e he)[0]'(by omega) = (circ e he).pt (θ1 e he) := by
        rw [arcChain_getElem]; simp only [arcChainPt, ↓reduceIte]
        rw [hang_getD e he 0 (by omega), splitAngles_head]
      have hb : (chains e he)[1]'hk = (circ e he).pt (θ1 e he + trimDelta (circ e he) ρ) := by
        have h1_lt : 1 + 1 < (chains e he).length := by
          have h1 : 1 ≤ (angsOf e he).length - 1 := by omega
          have h2 : 5 ≤ N + 3 := by omega
          have := Nat.mul_le_mul h1 h2; omega
        obtain ⟨hq, hc⟩ := hchain_int_cases e he 1 (by omega) h1_lt
        have hq0 : (1 - 1) / (N + 3) = 0 := by simp
        have hr0 : (1 - 1) % (N + 3) = 0 := by simp
        rcases hc with ⟨_, hpt, _, _, _, _⟩ | ⟨hrem, _⟩ | ⟨hrem, _⟩
        · rw [hpt]; simp only [hq0, hr0]; rw [(htrimmed_endpoints e he 0 (by omega)).1, splitAngles_head]
        · omega
        · omega
      rcases hends e he with ⟨u, _, _, hu, _⟩
      have hd := (trimDelta_props (circ e he) hρ_pos (hρ_rad _ (hcirc_mem e he))).2.2.2.1 (θ1 e he)
      refine ⟨fun h => by rw [ha, hb] at h; rw [← h, distSq2_self] at hd; linarith [hρ2_pos],
        Or.inl ⟨(circ e he).pt (θ1 e he), hu ▸ u.2, (circ e he).pt (θ1 e he + trimDelta (circ e he) ρ),
          hd, by rw [ha, hb], Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
    · by_cases hkl : k + 2 = (chains e he).length
      · set m := (angsOf e he).length - 1
        have hb : (chains e he)[k + 1]'hk = (circ e he).pt (θ2 e he) := by
          rw [arcChain_getElem]; unfold arcChainPt
          have h1' : k + 1 ≠ 0 := by omega
          have h2' : k + 1 + 1 = ((angsOf e he).length - 1) * (N + 3) := by rw [← hcl]; omega
          simp only [h1', ↓reduceIte, h2']
          rw [hang_getD e he m (by omega), splitAngles_last]
        have ha : (chains e he)[k]'(by omega) = (circ e he).pt (θ2 e he - trimDelta (circ e he) ρ) := by
          obtain ⟨hq, hc⟩ := hchain_int_cases e he k (by omega) hk
          have hqm : (k - 1) / (N + 3) = m - 1 := by
            have hk_eq : k - 1 = (m - 1) * (N + 3) + N := by
              have hm1 : 1 ≤ m := by omega
              have : m * (N + 3) = (m - 1) * (N + 3) + (N + 3) := nat_mul_sub_one_add hm1
              omega
            rw [hk_eq, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
          have hrm : (k - 1) % (N + 3) = N := by
            have hk_eq : k - 1 = (m - 1) * (N + 3) + N := by
              have hm1 : 1 ≤ m := by omega
              have : m * (N + 3) = (m - 1) * (N + 3) + (N + 3) := nat_mul_sub_one_add hm1
              omega
            rw [hk_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rcases hc with ⟨_, hpt, _, _, _, _⟩ | ⟨hrem, _⟩ | ⟨hrem, _⟩
          · rw [hpt]; simp only [hqm, hrm]
            have hidx : m - 1 + 1 = m := by omega
            rw [(htrimmed_endpoints e he (m - 1) (by omega)).2]
            have hget : (angsOf e he)[m - 1 + 1]'(by omega) = (angsOf e he)[(angsOf e he).length - 1]'(by omega) := by
              congr 1
            rw [hget, splitAngles_last]
          · omega
          · omega
        rcases hends e he with ⟨_, v, _, _, hv⟩
        have hd := (trimDelta_props (circ e he) hρ_pos (hρ_rad _ (hcirc_mem e he))).2.2.2.2 (θ2 e he)
        refine ⟨fun h => by rw [ha, hb] at h; rw [h, distSq2_self] at hd; linarith [hρ2_pos],
          Or.inl ⟨(circ e he).pt (θ2 e he), hv ▸ v.2, (circ e he).pt (θ2 e he - trimDelta (circ e he) ρ),
            hd, by rw [ha, hb, openSeg_symm], Or.inr ⟨hkl, rfl, rfl⟩⟩⟩
      · -- Both `k` and `k + 1` are internal vertices!
        have hne_ab : (chains e he)[k]'(by omega) ≠ (chains e he)[k + 1]'hk := fun h => by
          have := (hint_inj e he e he k (k + 1) (by omega) hk (by omega) (by omega) h).2; omega
        refine ⟨hne_ab, ?_⟩
        obtain ⟨hq1, hc1⟩ := hchain_int_cases e he k (by omega) hk
        obtain ⟨hq2, hc2⟩ := hchain_int_cases e he (k + 1) (by omega) (by omega)
        set q := (k - 1) / (N + 3); set rem := (k - 1) % (N + 3)
        have hdiv : q * (N + 3) + rem = k - 1 := by
          have := Nat.div_add_mod (k - 1) (N + 3); rw [Nat.mul_comm] at this; exact this
        have hrem_lt : rem < N + 3 := Nat.mod_lt _ (by omega)
        have hk_pos : 0 < k := by omega
        have hk2_lt : k + 2 < (chains e he).length := by omega
        by_cases hremN : rem < N
        · -- Trimmed chord `(q, rem) → (q, rem + 1)`
          have hq_next : (k + 1 - 1) / (N + 3) = q := by
            have hk_eq : k + 1 - 1 = q * (N + 3) + (rem + 1) := by omega
            rw [hk_eq, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
          have hr_next : (k + 1 - 1) % (N + 3) = rem + 1 := by
            have hk_eq : k + 1 - 1 = q * (N + 3) + (rem + 1) := by omega
            rw [hk_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rcases hc1 with ⟨_, hpt1, _⟩ | ⟨hrem, _⟩ | ⟨hrem, _⟩
          · rcases hc2 with ⟨_, hpt2, _⟩ | ⟨hrem, _⟩ | ⟨hrem, _⟩
            · right; left
              refine ⟨q, hq1, rem, hremN, hk_pos, hk2_lt, rfl, rfl, hpt1, ?_⟩
              rw [hpt2]; simp only [hq_next, hr_next]
            · omega
            · omega
          · omega
          · omega
        · by_cases hrem_eqN : rem = N
          · -- Annulus-in segment `(T(e, q, N), pin(e, q + 1))`
            have hq_next : (k + 1 - 1) / (N + 3) = q := by
              have hk_eq : k + 1 - 1 = q * (N + 3) + (N + 1) := by omega
              rw [hk_eq, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
            have hr_next : (k + 1 - 1) % (N + 3) = N + 1 := by
              have hk_eq : k + 1 - 1 = q * (N + 3) + (N + 1) := by omega
              rw [hk_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            rcases hc1 with ⟨_, hpt1, _⟩ | ⟨hrem, _⟩ | ⟨hrem, _⟩
            · rcases hc2 with ⟨hrem, _⟩ | ⟨_, _, hw, hmem, hidx, hpt2⟩ | ⟨hrem, _⟩
              · omega
              · right; right; left
                simp only [hq_next] at hw hmem hidx hpt2
                set w := (circ e he).pt ((angsOf e he)[q + 1]'hq1)
                have hsp := hinner_spec w hw
                have ha_eq : (chains e he)[k]'(by omega) = annPt w ρ (φinOf w ⟨e, he⟩) := by
                  rw [hpt1]; simp only [hrem_eqN]
                  rw [(htrimmed_endpoints e he q hq1).2, (hsp.2.2.1 ⟨e, he⟩ hmem).1]
                  rw [hidx, hang_getD e he (q + 1) hq1]
                refine ⟨w, hw, hmem, φinOf w ⟨e, he⟩, φinOf w ⟨e, he⟩, φinOf w ⟨e, he⟩,
                  by simp [hsp.1], by simp [hsp.1], by simp; norm_num,
                  by rw [ha_eq, hpt2], Or.inl ⟨hrem_eqN, hidx.symm, rfl⟩⟩
              · omega
            · omega
            · omega
          · by_cases hrem_eqN1 : rem = N + 1
            · -- Perturbed inner chord `(pin(e, q + 1), pout(e, q + 1))`
              have hq_next : (k + 1 - 1) / (N + 3) = q := by
                have hk_eq : k + 1 - 1 = q * (N + 3) + (N + 2) := by omega
                rw [hk_eq, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]; omega
              have hr_next : (k + 1 - 1) % (N + 3) = N + 2 := by
                have hk_eq : k + 1 - 1 = q * (N + 3) + (N + 2) := by omega
                rw [hk_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              rcases hc1 with ⟨hrem, _⟩ | ⟨_, _, hw, hmem, hidx, hpt1⟩ | ⟨hrem, _⟩
              · omega
              · rcases hc2 with ⟨hrem, _⟩ | ⟨hrem, _⟩ | ⟨_, _, _, _, _, hpt2⟩
                · omega
                · omega
                · right; right; right
                  simp only [hq_next] at hpt2
                  exact ⟨_, hw, hmem, hrem_eqN1, hidx.symm, hpt1, hpt2⟩
              · omega
            · -- `rem = N + 2`: Annulus-out segment `(pout(e, q + 1), T(e, q + 1, 0))`
              have hrem_eqN2 : rem = N + 2 := by omega
              have hq_next : (k + 1 - 1) / (N + 3) = q + 1 := by
                have hk_eq : k + 1 - 1 = (q + 1) * (N + 3) + 0 := by rw [Nat.add_mul, one_mul, add_zero]; omega
                rw [hk_eq, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
              have hr_next : (k + 1 - 1) % (N + 3) = 0 := by
                have hk_eq : k + 1 - 1 = (q + 1) * (N + 3) + 0 := by rw [Nat.add_mul, one_mul, add_zero]; omega
                rw [hk_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              rcases hc1 with ⟨hrem, _⟩ | ⟨hrem, _⟩ | ⟨_, _, hw, hmem, hidx, hpt1⟩
              · omega
              · omega
              · rcases hc2 with ⟨_, hpt2, _⟩ | ⟨hrem, _⟩ | ⟨hrem, _⟩
                · right; right; left
                  set w := (circ e he).pt ((angsOf e he)[q + 1]'hq1)
                  have hsp := hinner_spec w hw
                  have hb_eq : (chains e he)[k + 1]'hk = annPt w ρ (φoutOf w ⟨e, he⟩) := by
                    rw [hpt2]; simp only [hq_next, hr_next]
                    rw [(htrimmed_endpoints e he (q + 1) (by omega)).1, (hsp.2.2.1 ⟨e, he⟩ hmem).2.1]
                    rw [hidx, hang_getD e he (q + 1) hq1]
                  have hcos_gt : (1 : ℝ) / 2 < Real.cos (φoutOf w ⟨e, he⟩ - β'Of w ⟨e, he⟩) := by
                    have hnear := (hsp.2.2.1 ⟨e, he⟩ hmem).2.2
                    have habs : |φoutOf w ⟨e, he⟩ - β'Of w ⟨e, he⟩| < Real.pi / 3 := by
                      rw [abs_sub_comm]; linarith [hsp.2.1, Real.pi_pos]
                    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
                    exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
                      ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
                  refine ⟨w, hw, hmem, φoutOf w ⟨e, he⟩, φoutOf w ⟨e, he⟩, β'Of w ⟨e, he⟩,
                    by simp [hsp.1], (hsp.2.2.1 ⟨e, he⟩ hmem).2.2, hcos_gt,
                    by rw [hpt1, hb_eq, openSeg_symm], Or.inr ⟨hrem_eqN2, hidx.symm, rfl⟩⟩
                · omega
                · omega
  -- H4: Helper — every point `p` in an open segment of each of the 4 classes lies strictly in its exclusive spatial region!
  exact hseg_class

set_option maxHeartbeats 800000 in
private lemma circ_mk_no_vert {Q : Finset P2} {G : SimpleGraph Q} [DecidableRel G.Adj]
    {𝒞 : Finset Circle2}
    {circ : ∀ e ∈ G.edgeFinset, Circle2}
    (_hcirc_mem : ∀ e (he : e ∈ G.edgeFinset), circ e he ∈ 𝒞)
    {θ1 θ2 : ∀ e ∈ G.edgeFinset, ℝ}
    (hθ_lt : ∀ e (he : e ∈ G.edgeFinset), θ1 e he < θ2 e he)
    (hθ_span : ∀ e (he : e ∈ G.edgeFinset), θ2 e he - θ1 e he < 2 * Real.pi)
    (_hends : ∀ e (he : e ∈ G.edgeFinset),
      ∃ u v : Q, e = s(u, v) ∧
        (circ e he).pt (θ1 e he) = u.1 ∧ (circ e he).pt (θ2 e he) = v.1)
    (d : CircData Q G 𝒞 circ θ1 θ2) (hi : CircIntProps d) (hseg_class : CircSegClass d) :
    (∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (hk : k + 1 < (d.chains e he).length)
      (q : P2), q ∈ Q → q ∉ openSeg ((d.chains e he)[k]'(Nat.lt_of_succ_lt hk)) ((d.chains e he)[k + 1]'hk)) ∧
    (∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (hk : k + 1 < (d.chains e he).length)
      (e' : Sym2 Q) (he' : e' ∈ G.edgeFinset) (j : ℕ) (hj : j < (d.chains e' he').length),
      (d.chains e' he')[j]'hj ∉ openSeg ((d.chains e he)[k]'(Nat.lt_of_succ_lt hk)) ((d.chains e he)[k + 1]'hk)) := by
  classical
  rcases d with ⟨I_pts, hI_notQ, ρ, η, N, hρ_pos, hη_pos, hN2, edgeAt, hedgeAt_mem, idxAt,
    εOf, φinOf, φoutOf, β'Of, hsub_no_S, hsub_disj, hsub_end_mem_S, hρ_sep, hρ_rad, hδ_props,
    hnonEnd_far, htrim_far, hh_props, hidxAt_spec, hidxAt_uniq, hinner_spec⟩
  let S_pts : Finset P2 := Q ∪ I_pts
  let angsOf : ∀ e (he : e ∈ G.edgeFinset), List ℝ :=
    fun e he => splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he)
  have hangs_len : ∀ e (he : e ∈ G.edgeFinset), 2 ≤ (angsOf e he).length :=
    fun e he => splitAngles_len I_pts (circ e he) (θ1 e he) (θ2 e he)
  have hang_getD : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r < (angsOf e he).length),
      (angsOf e he).getD r 0 = (angsOf e he)[r]'hr := fun e he r hr => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
  have hang_bounds : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      θ1 e he ≤ (angsOf e he)[r]'(Nat.lt_of_succ_lt hr) ∧
      (angsOf e he)[r]'(Nat.lt_of_succ_lt hr) < (angsOf e he)[r + 1]'hr ∧
      (angsOf e he)[r + 1]'hr ≤ θ2 e he := by
    intro e he r hr
    have hlt := splitAngles_strict I_pts (circ e he) (hθ_lt e he) hr
    have h1 : θ1 e he ≤ (angsOf e he)[r]'(Nat.lt_of_succ_lt hr) := by
      by_cases hr0 : r = 0
      · subst hr0; exact le_of_eq (splitAngles_head I_pts (circ e he) (θ1 e he) (θ2 e he)).symm
      · exact le_of_lt (splitAngles_mem_mid I_pts (circ e he) (by omega) hr).1
    have h2 : (angsOf e he)[r + 1]'hr ≤ θ2 e he := by
      by_cases hlast : r + 1 + 1 = (angsOf e he).length
      · have hget : (angsOf e he)[r + 1]'hr = (angsOf e he)[(angsOf e he).length - 1]'(by omega) := by
          congr 1; omega
        rw [hget]; exact le_of_eq (splitAngles_last I_pts (circ e he) (θ1 e he) (θ2 e he))
      · have hr' : r + 1 + 1 < (angsOf e he).length := by omega
        exact le_of_lt (splitAngles_mem_mid I_pts (circ e he) (by omega) hr').2.1
    exact ⟨h1, hlt, h2⟩
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
  have hρ2_4 : (ρ / 2) ^ 2 = ρ ^ 2 / 4 := by ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let outerIn (w : P2) (e : {e : Sym2 Q // e ∈ G.edgeFinset}) : P2 :=
    (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 - trimDelta (circ e.1 e.2) ρ)
  let outerOut (w : P2) (e : {e : Sym2 Q // e ∈ G.edgeFinset}) : P2 :=
    (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 + trimDelta (circ e.1 e.2) ρ)
  let pinFn (e : Sym2 Q) (he : e ∈ G.edgeFinset) (r : ℕ) : P2 :=
    let w := (circ e he).pt ((angsOf e he).getD r 0)
    annPt w (ρ / 2) (φinOf w ⟨e, he⟩)
  let poutFn (e : Sym2 Q) (he : e ∈ G.edgeFinset) (r : ℕ) : P2 :=
    let w := (circ e he).pt ((angsOf e he).getD r 0)
    annPt w (ρ / 2) (β'Of w ⟨e, he⟩)
  let chains : ∀ e ∈ G.edgeFinset, List P2 := fun e he =>
    arcChain (circ e he) (angsOf e he) (trimDelta (circ e he) ρ) N (pinFn e he) (poutFn e he)
  have hδ_props : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      let C := circ e he
      let δ := trimDelta C ρ
      let a := (angsOf e he)[r]'(Nat.lt_of_succ_lt hr)
      let b := (angsOf e he)[r + 1]'hr
      0 < δ ∧ δ < Real.pi / 6 ∧ 4 * δ < b - a ∧ 4 * δ < 2 * Real.pi - (b - a) ∧
      4 * C.radius ^ 2 * Real.sin (δ / 2) ^ 2 = ρ ^ 2 := hδ_props
  have hh_props : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      let C := circ e he
      let δ := trimDelta C ρ
      let a := (angsOf e he)[r]'(Nat.lt_of_succ_lt hr)
      let b := (angsOf e he)[r + 1]'hr
      let h := (b - a - 2 * δ) / (N : ℝ)
      0 < h ∧ h < Real.pi / 3 ∧ h < 2 * (Real.sin (3 * δ / 2) - Real.sin (δ / 2)) ∧
      C.radius * h < η / 3 ∧ C.radius * h < ρ := hh_props
  have hinner_spec : ∀ w (_ : w ∈ I_pts),
      0 < εOf w ∧ εOf w ≤ Real.pi / 6 ∧
      (∀ e ∈ edgeAt w,
        annPt w ρ (φinOf w e) = (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 - trimDelta (circ e.1 e.2) ρ) ∧
        annPt w ρ (φoutOf w e) = (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 + trimDelta (circ e.1 e.2) ρ) ∧
        |β'Of w e - φoutOf w e| < εOf w) ∧
      (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, e₁ ≠ e₂ →
        Real.cos (φinOf w e₁ - φinOf w e₂) ≤ Real.cos (2 * εOf w) ∧
        Real.cos (φoutOf w e₁ - φoutOf w e₂) ≤ Real.cos (2 * εOf w)) ∧
      (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w,
        Real.cos (φinOf w e₁ - φoutOf w e₂) ≤ Real.cos (2 * εOf w)) ∧
      (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, ∀ e₃ ∈ edgeAt w, ∀ p : P2,
        p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₁)) (annPt w (ρ / 2) (β'Of w e₁)) →
        p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₂)) (annPt w (ρ / 2) (β'Of w e₂)) →
        p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₃)) (annPt w (ρ / 2) (β'Of w e₃)) →
        e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃) := hinner_spec
  have hchain_len : ∀ e (he : e ∈ G.edgeFinset), (chains e he).length = ((angsOf e he).length - 1) * (N + 3) := hi.hchain_len
  have hlen : ∀ e (he : e ∈ G.edgeFinset), 2 ≤ (chains e he).length := hi.hlen
  have hends_chain : ∀ e (he : e ∈ G.edgeFinset),
      ∃ u v : Q, e = s(u, v) ∧
        (chains e he).head (by have := hlen e he; intro h; simp [h] at this) = u.1 ∧
        (chains e he).getLast (by have := hlen e he; intro h; simp [h] at this) = v.1 := hi.hends_chain
  have htrimmed_ball_prop : ∀ e (he : e ∈ G.edgeFinset) (q : ℕ) (hq : q + 1 < (angsOf e he).length)
      (j : ℕ) (_ : j < N) (p : P2),
      p ∈ closedSeg (trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N j)
                    (trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N (j + 1)) →
      (∃ p_arc ∈ closedArc (circ e he)
          (((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) + trimDelta (circ e he) ρ)
          (((angsOf e he)[q + 1]'hq) - trimDelta (circ e he) ρ),
        Real.sqrt (distSq2 p p_arc) < η / 3 ∧ Real.sqrt (distSq2 p p_arc) < ρ) ∧
      (∀ w ∈ Q ∪ I_pts,
        p ≠ (circ e he).pt (((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) + trimDelta (circ e he) ρ) →
        p ≠ (circ e he).pt (((angsOf e he)[q + 1]'hq) - trimDelta (circ e he) ρ) →
        ρ ^ 2 < distSq2 p w) := hi.htrimmed_ball_prop
  have htrimmed_endpoints : ∀ e (he : e ∈ G.edgeFinset) (q : ℕ) (hq : q + 1 < (angsOf e he).length),
      trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N 0 =
        (circ e he).pt (((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) + trimDelta (circ e he) ρ) ∧
      trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N N =
        (circ e he).pt (((angsOf e he)[q + 1]'hq) - trimDelta (circ e he) ρ) := hi.htrimmed_endpoints
  have hballs_disj : ∀ w₁ ∈ Q ∪ I_pts, ∀ w₂ ∈ Q ∪ I_pts, w₁ ≠ w₂ →
      ∀ p : P2, distSq2 p w₁ ≤ ρ ^ 2 → ρ ^ 2 < distSq2 p w₂ := hi.hballs_disj
  have hchain_int_cases : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (_ : 0 < k) (hk2 : k + 1 < (chains e he).length),
      let q := (k - 1) / (N + 3)
      let rem := (k - 1) % (N + 3)
      ∃ hq : q + 1 < (angsOf e he).length,
      (rem ≤ N ∧
        (chains e he)[k]'(Nat.lt_of_succ_lt hk2) = trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N rem ∧
        (chains e he)[k]'(Nat.lt_of_succ_lt hk2) ∈ openArc (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) ∧
        (rem = 0 → distSq2 ((chains e he)[k]'(Nat.lt_of_succ_lt hk2)) ((circ e he).pt ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq))) = ρ ^ 2) ∧
        (rem = N → distSq2 ((chains e he)[k]'(Nat.lt_of_succ_lt hk2)) ((circ e he).pt ((angsOf e he)[q + 1]'hq)) = ρ ^ 2) ∧
        (0 < rem → rem < N → ∀ w ∈ Q ∪ I_pts, ρ ^ 2 < distSq2 ((chains e he)[k]'(Nat.lt_of_succ_lt hk2)) w)) ∨
      (rem = N + 1 ∧ q + 1 + 1 < (angsOf e he).length ∧
        let w := (circ e he).pt ((angsOf e he)[q + 1]'hq)
        w ∈ I_pts ∧ ⟨e, he⟩ ∈ edgeAt w ∧ idxAt w ⟨e, he⟩ = q + 1 ∧
        (chains e he)[k]'(Nat.lt_of_succ_lt hk2) = annPt w (ρ / 2) (φinOf w ⟨e, he⟩)) ∨
      (rem = N + 2 ∧ q + 1 + 1 < (angsOf e he).length ∧
        let w := (circ e he).pt ((angsOf e he)[q + 1]'hq)
        w ∈ I_pts ∧ ⟨e, he⟩ ∈ edgeAt w ∧ idxAt w ⟨e, he⟩ = q + 1 ∧
        (chains e he)[k]'(Nat.lt_of_succ_lt hk2) = annPt w (ρ / 2) (β'Of w ⟨e, he⟩)) := hi.hchain_int_cases
  have hint_notQ : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (_ : 0 < k) (hk2 : k + 1 < (chains e he).length),
      (chains e he)[k]'(Nat.lt_of_succ_lt hk2) ∉ Q := hi.hint_notQ
  have hint_inj : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (k₁ k₂ : ℕ) (_ : 0 < k₁) (hk1 : k₁ + 1 < (chains e₁ h1).length)
      (_ : 0 < k₂) (hk2 : k₂ + 1 < (chains e₂ h2).length),
      (chains e₁ h1)[k₁]'(Nat.lt_of_succ_lt hk1) = (chains e₂ h2)[k₂]'(Nat.lt_of_succ_lt hk2) → e₁ = e₂ ∧ k₁ = k₂ := hi.hint_inj
  have hseg_class : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (hk : k + 1 < (chains e he).length),
      let a := (chains e he)[k]'(Nat.lt_of_succ_lt hk)
      let b := (chains e he)[k + 1]'hk
      (a ≠ b) ∧
      ((∃ w ∈ Q, ∃ u : P2, distSq2 u w = ρ ^ 2 ∧ openSeg a b = openSeg w u ∧
          (k = 0 ∧ w = (circ e he).pt (θ1 e he) ∧ u = (circ e he).pt (θ1 e he + trimDelta (circ e he) ρ) ∨
           k + 2 = (chains e he).length ∧ w = (circ e he).pt (θ2 e he) ∧ u = (circ e he).pt (θ2 e he - trimDelta (circ e he) ρ))) ∨
       (∃ q, ∃ hq : q + 1 < (angsOf e he).length, ∃ j, j < N ∧
          0 < k ∧ k + 2 < (chains e he).length ∧ q = (k - 1) / (N + 3) ∧ j = (k - 1) % (N + 3) ∧
          a = trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N j ∧
          b = trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N (j + 1)) ∨
       (∃ w ∈ I_pts, ∃ _ : ⟨e, he⟩ ∈ edgeAt w, ∃ γ φ₁ φ₂ : ℝ,
          |φ₁ - γ| < εOf w ∧ |φ₂ - γ| < εOf w ∧
          (1 : ℝ) / 2 < Real.cos (φ₁ - φ₂) ∧
          openSeg a b = openSeg (annPt w ρ φ₁) (annPt w (ρ / 2) φ₂) ∧
          ((k - 1) % (N + 3) = N ∧ (k - 1) / (N + 3) + 1 = idxAt w ⟨e, he⟩ ∧ γ = φinOf w ⟨e, he⟩ ∨
           (k - 1) % (N + 3) = N + 2 ∧ (k - 1) / (N + 3) + 1 = idxAt w ⟨e, he⟩ ∧ γ = φoutOf w ⟨e, he⟩)) ∨
       (∃ w ∈ I_pts, ∃ _ : ⟨e, he⟩ ∈ edgeAt w,
          (k - 1) % (N + 3) = N + 1 ∧ (k - 1) / (N + 3) + 1 = idxAt w ⟨e, he⟩ ∧
          a = annPt w (ρ / 2) (φinOf w ⟨e, he⟩) ∧ b = annPt w (ρ / 2) (β'Of w ⟨e, he⟩))) := hseg_class

  have hno_Q_on_seg : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (hk : k + 1 < (chains e he).length)
      (q : P2), q ∈ Q → q ∉ openSeg ((chains e he)[k]'(by omega)) ((chains e he)[k + 1]'hk) := by
    intro e he k hk q hq hp
    rcases (hseg_class e he k hk).2 with ⟨w, hwQ, u, hu, hseg, _⟩ | ⟨r, hr, j, hj, _, _, _, _, ha, hb⟩ |
        ⟨w, hwI, _, _, φ₁, φ₂, _, _, hcos, hseg, _⟩ | ⟨w, hwI, hmem, _, _, ha, hb⟩
    · rw [hseg] at hp
      have hd := openSeg_radial_distSq hρ_pos hu hp
      by_cases hqw : q = w
      · rw [hqw, distSq2_self] at hd; linarith
      · have := hballs_disj w (Finset.mem_union_left _ hwQ) q (Finset.mem_union_left _ hq) (Ne.symm hqw) q (le_of_lt hd.2)
        rw [distSq2_self] at this; linarith [hρ2_pos, hρ2_4]
    · rw [ha, hb] at hp
      have hprop := (htrimmed_ball_prop e he r hr j hj q (openSeg_subset_closedSeg _ _ hp)).2 q
        (Finset.mem_union_left _ hq)
        (fun h => hsub_no_S e he r hr q (Finset.mem_union_left _ hq)
          ⟨_, by linarith [(hδ_props e he r hr).1], by linarith [(hδ_props e he r hr).1, (hδ_props e he r hr).2.2.1], h⟩)
        (fun h => hsub_no_S e he r hr q (Finset.mem_union_left _ hq)
          ⟨_, by linarith [(hδ_props e he r hr).1, (hδ_props e he r hr).2.2.1], by linarith [(hδ_props e he r hr).1], h⟩)
      rw [distSq2_self] at hprop; linarith [hρ2_pos, hρ2_4]
    · rw [hseg] at hp
      have hd := openSeg_annulus_distSq hρ_pos hcos hp
      have hne : w ≠ q := fun h => hI_notQ w hwI (h ▸ hq)
      have := hballs_disj w (Finset.mem_union_right _ hwI) q (Finset.mem_union_left _ hq) hne q (le_of_lt hd.2)
      rw [distSq2_self] at this; linarith [hρ2_pos, hρ2_4]
    · rw [ha, hb] at hp
      have hsp := hinner_spec w hwI
      have hne_ab := (hseg_class e he k hk).1
      rw [ha, hb] at hne_ab
      have hd := openSeg_chord_distSq_lt (distSq2_annPt w (ρ / 2) _) (distSq2_annPt w (ρ / 2) _) hne_ab hp
      have hne : w ≠ q := fun h => hI_notQ w hwI (h ▸ hq)
      have := hballs_disj w (Finset.mem_union_right _ hwI) q (Finset.mem_union_left _ hq) hne q (by linarith [hρ2_pos, hρ2_4])
      rw [distSq2_self] at this; linarith [hρ2_pos, hρ2_4]
  have hno_vert_on_seg : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (hk : k + 1 < (chains e he).length)
      (e' : Sym2 Q) (he' : e' ∈ G.edgeFinset) (j : ℕ) (hj : j < (chains e' he').length),
      (chains e' he')[j]'hj ∉ openSeg ((chains e he)[k]'(by omega)) ((chains e he)[k + 1]'hk) := by
    intro e he k hk e' he' j hj hp
    -- First handle endpoints of `e'` (`j = 0` or `j + 1 = len`): those are in `Q`!
    by_cases hj0 : j = 0
    · subst hj0
      rcases hends_chain e' he' with ⟨u, _, _, hu, _⟩
      have hne' : chains e' he' ≠ [] := by have := hlen e' he'; intro h; simp [h] at this
      rw [← List.head_eq_getElem_zero hne', hu] at hp
      exact hno_Q_on_seg e he k hk u.1 u.2 hp
    · by_cases hjl : j + 1 = (chains e' he').length
      · rcases hends_chain e' he' with ⟨_, v, _, _, hv⟩
        have hgl : (chains e' he')[j]'hj = (chains e' he').getLast (by have := hlen e' he'; intro h; simp [h] at this) := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hgl, hv] at hp
        exact hno_Q_on_seg e he k hk v.1 v.2 hp
      · -- Internal vertex `v = (chains e' he')[j]`: either `trimmedPt` (distance `≥ ρ` from every `w ∈ S_pts`) or `annPt` at `w' ∈ I_pts` (distance `= ρ/2` from `w'`)!
        obtain ⟨hq', hc'⟩ := hchain_int_cases e' he' j (by omega) (by omega)
        set v := (chains e' he')[j]'hj
        -- Helper: `v` has `distSq2 v w ≥ ρ²` (if trimmed) or `distSq2 v w' = (ρ/2)²` (if inner)!
        rcases (hseg_class e he k hk).2 with ⟨w, hwQ, u, hu, hseg, _⟩ | ⟨r, hr, idx, hidx, _, _, _, _, ha, hb⟩ |
            ⟨w, hwI, _, _, φ₁, φ₂, _, _, hcos, hseg, _⟩ | ⟨w, hwI, _, _, _, ha, hb⟩
        · -- Radial open segment in `B(w, ρ)` (`w ∈ Q`): `0 < d²(v, w) < ρ²`!
          rw [hseg] at hp
          have hd := openSeg_radial_distSq hρ_pos hu hp
          rcases hc' with ⟨hrem', hpt', _, hr0', hrN', hmid'⟩ | ⟨_, _, hw', _, _, hpt'⟩ | ⟨_, _, hw', _, _, hpt'⟩
          · -- `v` is a `trimmedPt` ⇒ `ρ² ≤ distSq2 v w`, contradiction!
            by_cases h0 : (j - 1) % (N + 3) = 0
            · have hdw := hr0' h0
              by_cases hweq : w = (circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3)]'(by omega))
              · rw [hweq] at hd; linarith
              · have := hballs_disj _ (hsub_end_mem_S e' he' _ (Nat.lt_of_succ_lt hq')) w (Finset.mem_union_left _ hwQ)
                  (Ne.symm hweq) v (le_of_eq hdw); linarith
            · by_cases hN : (j - 1) % (N + 3) = N
              · have hdw := hrN' hN
                by_cases hweq : w = (circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq')
                · rw [hweq] at hd; linarith
                · have := hballs_disj _ (hsub_end_mem_S e' he' _ hq') w (Finset.mem_union_left _ hwQ)
                    (Ne.symm hweq) v (le_of_eq hdw); linarith
              · have := hmid' (by omega) (by omega) w (Finset.mem_union_left _ hwQ); linarith
          · have hne : (circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq') ≠ w :=
              fun h => hI_notQ _ hw' (h ▸ hwQ)
            have hdv : distSq2 v ((circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq')) ≤ ρ ^ 2 := by
              rw [hpt', distSq2_annPt]; linarith [hρ2_pos, hρ2_4]
            have := hballs_disj _ (Finset.mem_union_right _ hw') w (Finset.mem_union_left _ hwQ) hne v hdv
            linarith
          · have hne : (circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq') ≠ w :=
              fun h => hI_notQ _ hw' (h ▸ hwQ)
            have hdv : distSq2 v ((circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq')) ≤ ρ ^ 2 := by
              rw [hpt', distSq2_annPt]; linarith [hρ2_pos, hρ2_4]
            have := hballs_disj _ (Finset.mem_union_right _ hw') w (Finset.mem_union_left _ hwQ) hne v hdv
            linarith
        · -- Trimmed-arc open chord on `(e, r, idx)`: every point has `ρ² < distSq2 p w` for ALL `w ∈ S_pts`,
          -- AND distance `< η / 3` from trimmed arc `(e, r)`!
          rw [ha, hb] at hp
          have hne_end_a : v ≠ (circ e he).pt (((angsOf e he)[r]'(by omega)) + trimDelta (circ e he) ρ) := by
            intro h
            have hleft : (chains e he)[k]'(by omega) = (circ e he).pt (((angsOf e he)[r]'(by omega)) + trimDelta (circ e he) ρ) →
                v ≠ (chains e he)[k]'(by omega) := fun _ hveq =>
              left_notMem_openSeg (by have hne_ab := (hseg_class e he k hk).1; rwa [ha, hb] at hne_ab)
                (by rwa [hveq.trans ha] at hp)
            by_cases hidx0 : idx = 0
            · subst hidx0
              have ha' : (chains e he)[k]'(by omega) = (circ e he).pt (((angsOf e he)[r]'(by omega)) + trimDelta (circ e he) ρ) := by
                rw [ha, (htrimmed_endpoints e he r hr).1]
              exact hleft ha' (h.trans ha'.symm)
            · have hdp := hδ_props e he r hr
              have hhp := hh_props e he r hr
              have hpt_a : (circ e he).pt (((angsOf e he)[r]'(by omega)) + trimDelta (circ e he) ρ) ∉
                  openSeg (trimmedPt (circ e he) ((angsOf e he)[r]'(by omega)) ((angsOf e he)[r + 1]'hr) (trimDelta (circ e he) ρ) N idx)
                          (trimmedPt (circ e he) ((angsOf e he)[r]'(by omega)) ((angsOf e he)[r + 1]'hr) (trimDelta (circ e he) ρ) N (idx + 1)) := by
                unfold trimmedPt
                apply circle2_pt_notMem_openSeg_chord (circ e he)
                · push_cast; linarith [hhp.1]
                · push_cast; linarith [hhp.2.1, Real.pi_pos]
                · apply (circ e he).pt_ne_of_lt_two_pi
                  · have : (0 : ℝ) < (idx : ℝ) := by exact_mod_cast (show 0 < idx by omega)
                    linarith [mul_pos this hhp.1]
                  · have hle : (idx : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt hidx)
                    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hhp.1)
                    have hNh : (N : ℝ) * (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) =
                        (angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ := by exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
                    obtain ⟨ha', _, hb'⟩ := hang_bounds e he r hr
                    linarith [hθ_span e he, hdp.1]
                · apply (circ e he).pt_ne_of_lt_two_pi
                  · have : (0 : ℝ) < ((idx + 1 : ℕ) : ℝ) := by positivity
                    linarith [mul_pos this hhp.1]
                  · have hle : ((idx + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show idx + 1 ≤ N by omega)
                    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hhp.1)
                    have hNh : (N : ℝ) * (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) =
                        (angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ := by exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
                    obtain ⟨ha', _, hb'⟩ := hang_bounds e he r hr
                    linarith [hθ_span e he, hdp.1]
              exact hpt_a (h ▸ hp)
          have hne_end_b : v ≠ (circ e he).pt (((angsOf e he)[r + 1]'hr) - trimDelta (circ e he) ρ) := by
            intro h
            have hdp := hδ_props e he r hr
            have hhp := hh_props e he r hr
            by_cases hidxN : idx + 1 = N
            · have hb' : (chains e he)[k + 1]'hk = (circ e he).pt (((angsOf e he)[r + 1]'hr) - trimDelta (circ e he) ρ) := by
                rw [hb, hidxN, (htrimmed_endpoints e he r hr).2]
              exact right_notMem_openSeg (by have hne_ab := (hseg_class e he k hk).1; rwa [ha, hb] at hne_ab)
                (by rwa [h.trans (hb'.symm.trans hb)] at hp)
            · have hpt_b : (circ e he).pt (((angsOf e he)[r + 1]'hr) - trimDelta (circ e he) ρ) ∉
                  openSeg (trimmedPt (circ e he) ((angsOf e he)[r]'(by omega)) ((angsOf e he)[r + 1]'hr) (trimDelta (circ e he) ρ) N idx)
                          (trimmedPt (circ e he) ((angsOf e he)[r]'(by omega)) ((angsOf e he)[r + 1]'hr) (trimDelta (circ e he) ρ) N (idx + 1)) := by
                unfold trimmedPt
                apply circle2_pt_notMem_openSeg_chord (circ e he)
                · push_cast; linarith [hhp.1]
                · push_cast; linarith [hhp.2.1, Real.pi_pos]
                · apply ((circ e he).pt_ne_of_lt_two_pi _ _).symm
                  · have hlt : (idx : ℝ) < (N : ℝ) := by exact_mod_cast hidx
                    have hmul := mul_lt_mul_of_pos_right hlt hhp.1
                    have hNh : (N : ℝ) * (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) =
                        (angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ := by exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
                    linarith
                  · have hnn : 0 ≤ (idx : ℝ) * (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) :=
                      mul_nonneg (Nat.cast_nonneg _) (le_of_lt hhp.1)
                    obtain ⟨ha', _, hb'⟩ := hang_bounds e he r hr
                    linarith [hθ_span e he, hdp.1]
                · apply ((circ e he).pt_ne_of_lt_two_pi _ _).symm
                  · have hlt : ((idx + 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast (show idx + 1 < N by omega)
                    have hmul := mul_lt_mul_of_pos_right hlt hhp.1
                    have hNh : (N : ℝ) * (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) =
                        (angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ := by exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
                    linarith
                  · have hnn : 0 ≤ ((idx + 1 : ℕ) : ℝ) * (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) :=
                      mul_nonneg (Nat.cast_nonneg _) (le_of_lt hhp.1)
                    obtain ⟨ha', _, hb'⟩ := hang_bounds e he r hr
                    linarith [hθ_span e he, hdp.1]
              exact hpt_b (h ▸ hp)
          obtain ⟨⟨p_arc, hp_arc, hp_eta, _⟩, hp_out⟩ := htrimmed_ball_prop e he r hr idx hidx v (openSeg_subset_closedSeg _ _ hp)
          rcases hc' with ⟨hrem', hpt', _, _, _, _⟩ | ⟨_, _, hw', _, _, hpt'⟩ | ⟨_, _, hw', _, _, hpt'⟩
          · -- `v` is a `trimmedPt` on `(e', q')`: if `(e', q') = (e, r)`, use `circle2_pt_notMem_openSeg_chord`; else distance `≥ η`!
            by_cases hsame : e' = e ∧ (j - 1) / (N + 3) = r
            · rcases hsame with ⟨he_eq, hqq⟩
              subst e'
              have hhp := hh_props e he r hr
              have hdp := hδ_props e he r hr
              have hne1 : v ≠ (chains e he)[k]'(by omega) := fun h =>
                left_notMem_openSeg (by have hne_ab := (hseg_class e he k hk).1; rwa [ha, hb] at hne_ab)
                  (by rwa [h.trans ha] at hp)
              have hne2 : v ≠ (chains e he)[k + 1]'hk := fun h =>
                right_notMem_openSeg (by have hne_ab := (hseg_class e he k hk).1; rwa [ha, hb] at hne_ab)
                  (by rwa [h.trans hb] at hp)
              rw [hpt'] at hp
              simp only [hqq] at hp
              unfold trimmedPt at hp
              rw [hpt', ha] at hne1; rw [hpt', hb] at hne2
              simp only [hqq] at hne1 hne2
              exact circle2_pt_notMem_openSeg_chord (circ e he)
                (by push_cast; linarith [hhp.1]) (by push_cast; linarith [hhp.2.1, Real.pi_pos])
                hne1 hne2 hp
            · -- Different sub-arcs: `v` lies in trimmed closedArc of `(e', q')`, so `dist(v, p_arc) ≥ η`, contradicting `hp_eta < η / 3`!
              have hne_or : e ≠ e' ∨ r ≠ (j - 1) / (N + 3) := by
                by_contra h; push Not at h; exact hsame ⟨h.1.symm, h.2.symm⟩
              have hv_arc : v ∈ closedArc (circ e' he')
                  (((angsOf e' he')[(j - 1) / (N + 3)]'(by omega)) + trimDelta (circ e' he') ρ)
                  (((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq') - trimDelta (circ e' he') ρ) := by
                rw [hpt']; unfold trimmedPt
                have hhp' := hh_props e' he' ((j - 1) / (N + 3)) hq'
                refine ⟨_, ?_, ?_, rfl⟩
                · have : 0 ≤ (((j - 1) % (N + 3) : ℕ) : ℝ) * _ := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hhp'.1)
                  linarith
                · have hle : (((j - 1) % (N + 3) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrem'
                  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hhp'.1)
                  have hNh : (N : ℝ) * (((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq' - (angsOf e' he')[(j - 1) / (N + 3)]'(by omega) - 2 * trimDelta (circ e' he') ρ) / (N : ℝ)) =
                      (angsOf e' he')[(j - 1) / (N + 3) + 1]'hq' - (angsOf e' he')[(j - 1) / (N + 3)]'(by omega) - 2 * trimDelta (circ e' he') ρ := by
                    exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
                  linarith
              have hfar := htrim_far e he r hr e' he' ((j - 1) / (N + 3)) hq' hne_or p_arc hp_arc v hv_arc
              have hsym : distSq2 p_arc v = distSq2 v p_arc := by unfold distSq2 normSq2 sub2; ring
              rw [hsym] at hfar; linarith
          · have hd := hp_out _ (Finset.mem_union_right _ hw') hne_end_a hne_end_b
            rw [hpt', distSq2_annPt] at hd; linarith [hρ2_pos, hρ2_4]
          · have hd := hp_out _ (Finset.mem_union_right _ hw') hne_end_a hne_end_b
            rw [hpt', distSq2_annPt] at hd; linarith [hρ2_pos, hρ2_4]
        · -- Open annulus `(ρ/2)² < d²(v, w) < ρ²` (`w ∈ I_pts`): NO chain vertex lies strictly in the open annulus!
          rw [hseg] at hp
          have hd := openSeg_annulus_distSq hρ_pos hcos hp
          rcases hc' with ⟨_, _, _, hr0', hrN', hmid'⟩ | ⟨_, _, hw', _, _, hpt'⟩ | ⟨_, _, hw', _, _, hpt'⟩
          · by_cases h0 : (j - 1) % (N + 3) = 0
            · have hdw := hr0' h0
              by_cases hweq : w = (circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3)]'(by omega))
              · rw [hweq] at hd; linarith
              · have := hballs_disj _ (hsub_end_mem_S e' he' _ (Nat.lt_of_succ_lt hq')) w (Finset.mem_union_right _ hwI)
                  (Ne.symm hweq) v (le_of_eq hdw); linarith
            · by_cases hN : (j - 1) % (N + 3) = N
              · have hdw := hrN' hN
                by_cases hweq : w = (circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq')
                · rw [hweq] at hd; linarith
                · have := hballs_disj _ (hsub_end_mem_S e' he' _ hq') w (Finset.mem_union_right _ hwI)
                    (Ne.symm hweq) v (le_of_eq hdw); linarith
              · have := hmid' (by omega) (by omega) w (Finset.mem_union_right _ hwI); linarith
          · by_cases hweq : (circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq') = w
            · rw [hweq] at hpt'; rw [hpt', distSq2_annPt] at hd; linarith
            · have hdv : distSq2 v ((circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq')) ≤ ρ ^ 2 := by
                rw [hpt', distSq2_annPt]; linarith [hρ2_pos, hρ2_4]
              have := hballs_disj _ (Finset.mem_union_right _ hw') w (Finset.mem_union_right _ hwI) hweq v hdv
              linarith
          · by_cases hweq : (circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq') = w
            · rw [hweq] at hpt'; rw [hpt', distSq2_annPt] at hd; linarith
            · have hdv : distSq2 v ((circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq')) ≤ ρ ^ 2 := by
                rw [hpt', distSq2_annPt]; linarith [hρ2_pos, hρ2_4]
              have := hballs_disj _ (Finset.mem_union_right _ hw') w (Finset.mem_union_right _ hwI) hweq v hdv
              linarith
        · -- Open inner chord `d²(v, w) < (ρ/2)²` (`w ∈ I_pts`): NO chain vertex has `d²(v, w) < (ρ/2)²`!
          rw [ha, hb] at hp
          have hne_ab := (hseg_class e he k hk).1; rw [ha, hb] at hne_ab
          have hd := openSeg_chord_distSq_lt (distSq2_annPt w (ρ / 2) _) (distSq2_annPt w (ρ / 2) _) hne_ab hp
          rcases hc' with ⟨_, _, _, hr0', hrN', hmid'⟩ | ⟨_, _, hw', _, _, hpt'⟩ | ⟨_, _, hw', _, _, hpt'⟩
          · by_cases h0 : (j - 1) % (N + 3) = 0
            · have hdw := hr0' h0
              by_cases hweq : w = (circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3)]'(by omega))
              · rw [hweq] at hd; linarith [hρ2_pos, hρ2_4]
              · have := hballs_disj _ (hsub_end_mem_S e' he' _ (Nat.lt_of_succ_lt hq')) w (Finset.mem_union_right _ hwI)
                  (Ne.symm hweq) v (le_of_eq hdw); linarith [hρ2_pos, hρ2_4]
            · by_cases hN : (j - 1) % (N + 3) = N
              · have hdw := hrN' hN
                by_cases hweq : w = (circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq')
                · rw [hweq] at hd; linarith [hρ2_pos, hρ2_4]
                · have := hballs_disj _ (hsub_end_mem_S e' he' _ hq') w (Finset.mem_union_right _ hwI)
                    (Ne.symm hweq) v (le_of_eq hdw); linarith [hρ2_pos, hρ2_4]
              · have := hmid' (by omega) (by omega) w (Finset.mem_union_right _ hwI); linarith [hρ2_pos, hρ2_4]
          · by_cases hweq : (circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq') = w
            · rw [hweq] at hpt'; rw [hpt', distSq2_annPt] at hd; linarith
            · have hdv : distSq2 v ((circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq')) ≤ ρ ^ 2 := by
                rw [hpt', distSq2_annPt]; linarith [hρ2_pos, hρ2_4]
              have := hballs_disj _ (Finset.mem_union_right _ hw') w (Finset.mem_union_right _ hwI) hweq v hdv
              linarith [hρ2_pos, hρ2_4]
          · by_cases hweq : (circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq') = w
            · rw [hweq] at hpt'; rw [hpt', distSq2_annPt] at hd; linarith
            · have hdv : distSq2 v ((circ e' he').pt ((angsOf e' he')[(j - 1) / (N + 3) + 1]'hq')) ≤ ρ ^ 2 := by
                rw [hpt', distSq2_annPt]; linarith [hρ2_pos, hρ2_4]
              have := hballs_disj _ (Finset.mem_union_right _ hw') w (Finset.mem_union_right _ hwI) hweq v hdv
              linarith [hρ2_pos, hρ2_4]
  -- H5: Master intersection classification — TWO DISTINCT segments can ONLY intersect if BOTH are inner chords at the SAME `w ∈ I_pts` (for distinct edges `e₁ ≠ e₂ ∈ edgeAt w`)!
  exact ⟨hno_Q_on_seg, hno_vert_on_seg⟩

set_option maxHeartbeats 800000 in
private lemma circ_mk_inter_only_inner {Q : Finset P2} {G : SimpleGraph Q} [DecidableRel G.Adj]
    {𝒞 : Finset Circle2}
    {circ : ∀ e ∈ G.edgeFinset, Circle2}
    (_hcirc_mem : ∀ e (he : e ∈ G.edgeFinset), circ e he ∈ 𝒞)
    {θ1 θ2 : ∀ e ∈ G.edgeFinset, ℝ}
    (hθ_lt : ∀ e (he : e ∈ G.edgeFinset), θ1 e he < θ2 e he)
    (hθ_span : ∀ e (he : e ∈ G.edgeFinset), θ2 e he - θ1 e he < 2 * Real.pi)
    (_hends : ∀ e (he : e ∈ G.edgeFinset),
      ∃ u v : Q, e = s(u, v) ∧
        (circ e he).pt (θ1 e he) = u.1 ∧ (circ e he).pt (θ2 e he) = v.1)
    (d : CircData Q G 𝒞 circ θ1 θ2) (hi : CircIntProps d) (hseg_class : CircSegClass d) :
    CircInterOnlyInner d := by
  classical
  rcases d with ⟨I_pts, hI_notQ, ρ, η, N, hρ_pos, hη_pos, hN2, edgeAt, hedgeAt_mem, idxAt,
    εOf, φinOf, φoutOf, β'Of, hsub_no_S, hsub_disj, hsub_end_mem_S, hρ_sep, hρ_rad, hδ_props,
    hnonEnd_far, htrim_far, hh_props, hidxAt_spec, hidxAt_uniq, hinner_spec⟩
  let S_pts : Finset P2 := Q ∪ I_pts
  let angsOf : ∀ e (he : e ∈ G.edgeFinset), List ℝ :=
    fun e he => splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he)
  have hangs_len : ∀ e (he : e ∈ G.edgeFinset), 2 ≤ (angsOf e he).length :=
    fun e he => splitAngles_len I_pts (circ e he) (θ1 e he) (θ2 e he)
  have hang_getD : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r < (angsOf e he).length),
      (angsOf e he).getD r 0 = (angsOf e he)[r]'hr := fun e he r hr => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
  have hang_bounds : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      θ1 e he ≤ (angsOf e he)[r]'(Nat.lt_of_succ_lt hr) ∧
      (angsOf e he)[r]'(Nat.lt_of_succ_lt hr) < (angsOf e he)[r + 1]'hr ∧
      (angsOf e he)[r + 1]'hr ≤ θ2 e he := by
    intro e he r hr
    have hlt := splitAngles_strict I_pts (circ e he) (hθ_lt e he) hr
    have h1 : θ1 e he ≤ (angsOf e he)[r]'(Nat.lt_of_succ_lt hr) := by
      by_cases hr0 : r = 0
      · subst hr0; exact le_of_eq (splitAngles_head I_pts (circ e he) (θ1 e he) (θ2 e he)).symm
      · exact le_of_lt (splitAngles_mem_mid I_pts (circ e he) (by omega) hr).1
    have h2 : (angsOf e he)[r + 1]'hr ≤ θ2 e he := by
      by_cases hlast : r + 1 + 1 = (angsOf e he).length
      · have hget : (angsOf e he)[r + 1]'hr = (angsOf e he)[(angsOf e he).length - 1]'(by omega) := by
          congr 1; omega
        rw [hget]; exact le_of_eq (splitAngles_last I_pts (circ e he) (θ1 e he) (θ2 e he))
      · have hr' : r + 1 + 1 < (angsOf e he).length := by omega
        exact le_of_lt (splitAngles_mem_mid I_pts (circ e he) (by omega) hr').2.1
    exact ⟨h1, hlt, h2⟩
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
  have hρ2_4 : (ρ / 2) ^ 2 = ρ ^ 2 / 4 := by ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let outerIn (w : P2) (e : {e : Sym2 Q // e ∈ G.edgeFinset}) : P2 :=
    (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 - trimDelta (circ e.1 e.2) ρ)
  let outerOut (w : P2) (e : {e : Sym2 Q // e ∈ G.edgeFinset}) : P2 :=
    (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 + trimDelta (circ e.1 e.2) ρ)
  let pinFn (e : Sym2 Q) (he : e ∈ G.edgeFinset) (r : ℕ) : P2 :=
    let w := (circ e he).pt ((angsOf e he).getD r 0)
    annPt w (ρ / 2) (φinOf w ⟨e, he⟩)
  let poutFn (e : Sym2 Q) (he : e ∈ G.edgeFinset) (r : ℕ) : P2 :=
    let w := (circ e he).pt ((angsOf e he).getD r 0)
    annPt w (ρ / 2) (β'Of w ⟨e, he⟩)
  let chains : ∀ e ∈ G.edgeFinset, List P2 := fun e he =>
    arcChain (circ e he) (angsOf e he) (trimDelta (circ e he) ρ) N (pinFn e he) (poutFn e he)
  have hδ_props : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      let C := circ e he
      let δ := trimDelta C ρ
      let a := (angsOf e he)[r]'(Nat.lt_of_succ_lt hr)
      let b := (angsOf e he)[r + 1]'hr
      0 < δ ∧ δ < Real.pi / 6 ∧ 4 * δ < b - a ∧ 4 * δ < 2 * Real.pi - (b - a) ∧
      4 * C.radius ^ 2 * Real.sin (δ / 2) ^ 2 = ρ ^ 2 := hδ_props
  have hh_props : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      let C := circ e he
      let δ := trimDelta C ρ
      let a := (angsOf e he)[r]'(Nat.lt_of_succ_lt hr)
      let b := (angsOf e he)[r + 1]'hr
      let h := (b - a - 2 * δ) / (N : ℝ)
      0 < h ∧ h < Real.pi / 3 ∧ h < 2 * (Real.sin (3 * δ / 2) - Real.sin (δ / 2)) ∧
      C.radius * h < η / 3 ∧ C.radius * h < ρ := hh_props
  have hinner_spec : ∀ w (_ : w ∈ I_pts),
      0 < εOf w ∧ εOf w ≤ Real.pi / 6 ∧
      (∀ e ∈ edgeAt w,
        annPt w ρ (φinOf w e) = (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 - trimDelta (circ e.1 e.2) ρ) ∧
        annPt w ρ (φoutOf w e) = (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 + trimDelta (circ e.1 e.2) ρ) ∧
        |β'Of w e - φoutOf w e| < εOf w) ∧
      (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, e₁ ≠ e₂ →
        Real.cos (φinOf w e₁ - φinOf w e₂) ≤ Real.cos (2 * εOf w) ∧
        Real.cos (φoutOf w e₁ - φoutOf w e₂) ≤ Real.cos (2 * εOf w)) ∧
      (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w,
        Real.cos (φinOf w e₁ - φoutOf w e₂) ≤ Real.cos (2 * εOf w)) ∧
      (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, ∀ e₃ ∈ edgeAt w, ∀ p : P2,
        p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₁)) (annPt w (ρ / 2) (β'Of w e₁)) →
        p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₂)) (annPt w (ρ / 2) (β'Of w e₂)) →
        p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₃)) (annPt w (ρ / 2) (β'Of w e₃)) →
        e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃) := hinner_spec
  have hchain_len : ∀ e (he : e ∈ G.edgeFinset), (chains e he).length = ((angsOf e he).length - 1) * (N + 3) := hi.hchain_len
  have hlen : ∀ e (he : e ∈ G.edgeFinset), 2 ≤ (chains e he).length := hi.hlen
  have hends_chain : ∀ e (he : e ∈ G.edgeFinset),
      ∃ u v : Q, e = s(u, v) ∧
        (chains e he).head (by have := hlen e he; intro h; simp [h] at this) = u.1 ∧
        (chains e he).getLast (by have := hlen e he; intro h; simp [h] at this) = v.1 := hi.hends_chain
  have htrimmed_ball_prop : ∀ e (he : e ∈ G.edgeFinset) (q : ℕ) (hq : q + 1 < (angsOf e he).length)
      (j : ℕ) (_ : j < N) (p : P2),
      p ∈ closedSeg (trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N j)
                    (trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N (j + 1)) →
      (∃ p_arc ∈ closedArc (circ e he)
          (((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) + trimDelta (circ e he) ρ)
          (((angsOf e he)[q + 1]'hq) - trimDelta (circ e he) ρ),
        Real.sqrt (distSq2 p p_arc) < η / 3 ∧ Real.sqrt (distSq2 p p_arc) < ρ) ∧
      (∀ w ∈ Q ∪ I_pts,
        p ≠ (circ e he).pt (((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) + trimDelta (circ e he) ρ) →
        p ≠ (circ e he).pt (((angsOf e he)[q + 1]'hq) - trimDelta (circ e he) ρ) →
        ρ ^ 2 < distSq2 p w) := hi.htrimmed_ball_prop
  have htrimmed_endpoints : ∀ e (he : e ∈ G.edgeFinset) (q : ℕ) (hq : q + 1 < (angsOf e he).length),
      trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N 0 =
        (circ e he).pt (((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) + trimDelta (circ e he) ρ) ∧
      trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N N =
        (circ e he).pt (((angsOf e he)[q + 1]'hq) - trimDelta (circ e he) ρ) := hi.htrimmed_endpoints
  have hballs_disj : ∀ w₁ ∈ Q ∪ I_pts, ∀ w₂ ∈ Q ∪ I_pts, w₁ ≠ w₂ →
      ∀ p : P2, distSq2 p w₁ ≤ ρ ^ 2 → ρ ^ 2 < distSq2 p w₂ := hi.hballs_disj
  have hchain_int_cases : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (_ : 0 < k) (hk2 : k + 1 < (chains e he).length),
      let q := (k - 1) / (N + 3)
      let rem := (k - 1) % (N + 3)
      ∃ hq : q + 1 < (angsOf e he).length,
      (rem ≤ N ∧
        (chains e he)[k]'(Nat.lt_of_succ_lt hk2) = trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N rem ∧
        (chains e he)[k]'(Nat.lt_of_succ_lt hk2) ∈ openArc (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) ∧
        (rem = 0 → distSq2 ((chains e he)[k]'(Nat.lt_of_succ_lt hk2)) ((circ e he).pt ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq))) = ρ ^ 2) ∧
        (rem = N → distSq2 ((chains e he)[k]'(Nat.lt_of_succ_lt hk2)) ((circ e he).pt ((angsOf e he)[q + 1]'hq)) = ρ ^ 2) ∧
        (0 < rem → rem < N → ∀ w ∈ Q ∪ I_pts, ρ ^ 2 < distSq2 ((chains e he)[k]'(Nat.lt_of_succ_lt hk2)) w)) ∨
      (rem = N + 1 ∧ q + 1 + 1 < (angsOf e he).length ∧
        let w := (circ e he).pt ((angsOf e he)[q + 1]'hq)
        w ∈ I_pts ∧ ⟨e, he⟩ ∈ edgeAt w ∧ idxAt w ⟨e, he⟩ = q + 1 ∧
        (chains e he)[k]'(Nat.lt_of_succ_lt hk2) = annPt w (ρ / 2) (φinOf w ⟨e, he⟩)) ∨
      (rem = N + 2 ∧ q + 1 + 1 < (angsOf e he).length ∧
        let w := (circ e he).pt ((angsOf e he)[q + 1]'hq)
        w ∈ I_pts ∧ ⟨e, he⟩ ∈ edgeAt w ∧ idxAt w ⟨e, he⟩ = q + 1 ∧
        (chains e he)[k]'(Nat.lt_of_succ_lt hk2) = annPt w (ρ / 2) (β'Of w ⟨e, he⟩)) := hi.hchain_int_cases
  have hint_notQ : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (_ : 0 < k) (hk2 : k + 1 < (chains e he).length),
      (chains e he)[k]'(Nat.lt_of_succ_lt hk2) ∉ Q := hi.hint_notQ
  have hint_inj : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (k₁ k₂ : ℕ) (_ : 0 < k₁) (hk1 : k₁ + 1 < (chains e₁ h1).length)
      (_ : 0 < k₂) (hk2 : k₂ + 1 < (chains e₂ h2).length),
      (chains e₁ h1)[k₁]'(Nat.lt_of_succ_lt hk1) = (chains e₂ h2)[k₂]'(Nat.lt_of_succ_lt hk2) → e₁ = e₂ ∧ k₁ = k₂ := hi.hint_inj
  have hseg_class : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (hk : k + 1 < (chains e he).length),
      let a := (chains e he)[k]'(Nat.lt_of_succ_lt hk)
      let b := (chains e he)[k + 1]'hk
      (a ≠ b) ∧
      ((∃ w ∈ Q, ∃ u : P2, distSq2 u w = ρ ^ 2 ∧ openSeg a b = openSeg w u ∧
          (k = 0 ∧ w = (circ e he).pt (θ1 e he) ∧ u = (circ e he).pt (θ1 e he + trimDelta (circ e he) ρ) ∨
           k + 2 = (chains e he).length ∧ w = (circ e he).pt (θ2 e he) ∧ u = (circ e he).pt (θ2 e he - trimDelta (circ e he) ρ))) ∨
       (∃ q, ∃ hq : q + 1 < (angsOf e he).length, ∃ j, j < N ∧
          0 < k ∧ k + 2 < (chains e he).length ∧ q = (k - 1) / (N + 3) ∧ j = (k - 1) % (N + 3) ∧
          a = trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N j ∧
          b = trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N (j + 1)) ∨
       (∃ w ∈ I_pts, ∃ _ : ⟨e, he⟩ ∈ edgeAt w, ∃ γ φ₁ φ₂ : ℝ,
          |φ₁ - γ| < εOf w ∧ |φ₂ - γ| < εOf w ∧
          (1 : ℝ) / 2 < Real.cos (φ₁ - φ₂) ∧
          openSeg a b = openSeg (annPt w ρ φ₁) (annPt w (ρ / 2) φ₂) ∧
          ((k - 1) % (N + 3) = N ∧ (k - 1) / (N + 3) + 1 = idxAt w ⟨e, he⟩ ∧ γ = φinOf w ⟨e, he⟩ ∨
           (k - 1) % (N + 3) = N + 2 ∧ (k - 1) / (N + 3) + 1 = idxAt w ⟨e, he⟩ ∧ γ = φoutOf w ⟨e, he⟩)) ∨
       (∃ w ∈ I_pts, ∃ _ : ⟨e, he⟩ ∈ edgeAt w,
          (k - 1) % (N + 3) = N + 1 ∧ (k - 1) / (N + 3) + 1 = idxAt w ⟨e, he⟩ ∧
          a = annPt w (ρ / 2) (φinOf w ⟨e, he⟩) ∧ b = annPt w (ρ / 2) (β'Of w ⟨e, he⟩))) := hseg_class

  have hinter_only_inner : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (k₁ : ℕ) (hk1 : k₁ + 1 < (chains e₁ h1).length)
      (k₂ : ℕ) (hk2 : k₂ + 1 < (chains e₂ h2).length) (p : P2),
      (e₁ ≠ e₂ ∨ k₁ ≠ k₂) →
      p ∈ openSeg ((chains e₁ h1)[k₁]'(by omega)) ((chains e₁ h1)[k₁ + 1]'hk1) →
      p ∈ openSeg ((chains e₂ h2)[k₂]'(by omega)) ((chains e₂ h2)[k₂ + 1]'hk2) →
      ∃ w ∈ I_pts, ∃ hm1 : ⟨e₁, h1⟩ ∈ edgeAt w, ∃ hm2 : ⟨e₂, h2⟩ ∈ edgeAt w,
        e₁ ≠ e₂ ∧
        (chains e₁ h1)[k₁]'(by omega) = annPt w (ρ / 2) (φinOf w ⟨e₁, h1⟩) ∧
        (chains e₁ h1)[k₁ + 1]'hk1 = annPt w (ρ / 2) (β'Of w ⟨e₁, h1⟩) ∧
        (chains e₂ h2)[k₂]'(by omega) = annPt w (ρ / 2) (φinOf w ⟨e₂, h2⟩) ∧
        (chains e₂ h2)[k₂ + 1]'hk2 = annPt w (ρ / 2) (β'Of w ⟨e₂, h2⟩) := by
    intro e₁ h1 e₂ h2 k₁ hk1 k₂ hk2 p hne hp1 hp2
    -- Helper: for any trimmed open segment, `p` has `ρ² < distSq2 p w` for ALL `w ∈ S_pts`!
    have htrim_open_out : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length)
        (j : ℕ) (hj : j < N) (q : P2),
        q ∈ openSeg (trimmedPt (circ e he) ((angsOf e he)[r]'(by omega)) ((angsOf e he)[r + 1]'hr) (trimDelta (circ e he) ρ) N j)
                    (trimmedPt (circ e he) ((angsOf e he)[r]'(by omega)) ((angsOf e he)[r + 1]'hr) (trimDelta (circ e he) ρ) N (j + 1)) →
        ∀ w ∈ S_pts, ρ ^ 2 < distSq2 q w := by
      intro e he r hr j hj q hq w hw
      have hprop := (htrimmed_ball_prop e he r hr j hj q (openSeg_subset_closedSeg _ _ hq)).2 w hw
      have hdp := hδ_props e he r hr
      have hhp := hh_props e he r hr
      apply hprop
      · intro hq_eq
        by_cases hj0 : j = 0
        · subst hj0
          rw [hq_eq, ← (htrimmed_endpoints e he r hr).1] at hq
          have hne_ab : trimmedPt (circ e he) ((angsOf e he)[r]'(by omega)) ((angsOf e he)[r + 1]'hr) (trimDelta (circ e he) ρ) N 0 ≠
              trimmedPt (circ e he) ((angsOf e he)[r]'(by omega)) ((angsOf e he)[r + 1]'hr) (trimDelta (circ e he) ρ) N 1 := by
            unfold trimmedPt; apply (circ e he).pt_ne_of_lt_two_pi
            · simp; linarith [hhp.1]
            · simp; linarith [hhp.2.1, Real.pi_pos]
          exact left_notMem_openSeg hne_ab hq
        · rw [hq_eq] at hq; unfold trimmedPt at hq
          refine circle2_pt_notMem_openSeg_chord (circ e he) (by push_cast; linarith [hhp.1])
            (by push_cast; linarith [hhp.2.1, Real.pi_pos]) ?_ ?_ hq
          · apply (circ e he).pt_ne_of_lt_two_pi
            · have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
              linarith [mul_pos this hhp.1]
            · have hle : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt hj)
              have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hhp.1)
              have hNh : (N : ℝ) * (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) =
                  (angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ := by exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
              obtain ⟨ha', _, hb'⟩ := hang_bounds e he r hr; linarith [hθ_span e he, hdp.1]
          · apply (circ e he).pt_ne_of_lt_two_pi
            · have : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
              linarith [mul_pos this hhp.1]
            · have hle : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show j + 1 ≤ N by omega)
              have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hhp.1)
              have hNh : (N : ℝ) * (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) =
                  (angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ := by exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
              obtain ⟨ha', _, hb'⟩ := hang_bounds e he r hr; linarith [hθ_span e he, hdp.1]
      · intro hq_eq
        by_cases hjN : j + 1 = N
        · rw [hq_eq, hjN, ← (htrimmed_endpoints e he r hr).2] at hq
          have hne_ab : trimmedPt (circ e he) ((angsOf e he)[r]'(by omega)) ((angsOf e he)[r + 1]'hr) (trimDelta (circ e he) ρ) N j ≠
              trimmedPt (circ e he) ((angsOf e he)[r]'(by omega)) ((angsOf e he)[r + 1]'hr) (trimDelta (circ e he) ρ) N N := by
            unfold trimmedPt; apply (circ e he).pt_ne_of_lt_two_pi
            · have : (j : ℝ) < (N : ℝ) := by exact_mod_cast hj
              linarith [mul_lt_mul_of_pos_right this hhp.1]
            · have hle : (N : ℝ) - (j : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
              have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hhp.1)
              have hNh : (N : ℝ) * (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) =
                  (angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ := by exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
              obtain ⟨ha', _, hb'⟩ := hang_bounds e he r hr; linarith [hθ_span e he, hdp.1]
          exact right_notMem_openSeg hne_ab hq
        · rw [hq_eq] at hq; unfold trimmedPt at hq
          refine circle2_pt_notMem_openSeg_chord (circ e he) (by push_cast; linarith [hhp.1])
            (by push_cast; linarith [hhp.2.1, Real.pi_pos]) ?_ ?_ hq
          · apply ((circ e he).pt_ne_of_lt_two_pi _ _).symm
            · have hlt : (j : ℝ) < (N : ℝ) := by exact_mod_cast hj
              have hmul := mul_lt_mul_of_pos_right hlt hhp.1
              have hNh : (N : ℝ) * (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) =
                  (angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ := by exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
              linarith
            · have hnn : 0 ≤ (j : ℝ) * (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt hhp.1)
              obtain ⟨ha', _, hb'⟩ := hang_bounds e he r hr; linarith [hθ_span e he, hdp.1]
          · apply ((circ e he).pt_ne_of_lt_two_pi _ _).symm
            · have hlt : ((j + 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast (show j + 1 < N by omega)
              have hmul := mul_lt_mul_of_pos_right hlt hhp.1
              have hNh : (N : ℝ) * (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) =
                  (angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ := by exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
              linarith
            · have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) * (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ)) :=
                mul_nonneg (Nat.cast_nonneg _) (le_of_lt hhp.1)
              obtain ⟨ha', _, hb'⟩ := hang_bounds e he r hr; linarith [hθ_span e he, hdp.1]
    rcases (hseg_class e₁ h1 k₁ hk1).2 with
      ⟨w₁, hw1Q, u₁, hu1, hseg1, hc1⟩ | ⟨r₁, hr1, j₁, hj1, hk1_pos, _, hq1_eq, hj1_eq, ha1, hb1⟩ |
      ⟨w₁, hw1I, hm1, γ₁, φ1a, φ1b, h1a, h1b, hcos1, hseg1, hc1⟩ | ⟨w₁, hw1I, hm1, hrem1, hidx1, ha1, hb1⟩
    · -- Class 1 (`e₁, k₁` radial at `w₁ ∈ Q`): `distSq2 p w₁ < ρ²`
      rw [hseg1] at hp1
      have hd1 := openSeg_radial_distSq hρ_pos hu1 hp1
      rcases (hseg_class e₂ h2 k₂ hk2).2 with
        ⟨w₂, hw2Q, u₂, hu2, hseg2, hc2⟩ | ⟨r₂, hr2, j₂, hj2, _, _, _, _, ha2, hb2⟩ |
        ⟨w₂, hw2I, _, _, _, _, _, _, hcos2, hseg2, _⟩ | ⟨w₂, hw2I, _, _, _, ha2, hb2⟩
      · rw [hseg2] at hp2
        have hd2 := openSeg_radial_distSq hρ_pos hu2 hp2
        have hww : w₁ = w₂ := by
          by_contra hne_w
          have := hballs_disj w₁ (Finset.mem_union_left _ hw1Q) w₂ (Finset.mem_union_left _ hw2Q) hne_w p (le_of_lt hd1.2)
          linarith
        subst hww
        -- `u₁ ≠ u₂`: they lie in open arcs of two distinct sub-arcs (or same sub-arc opposite ends)!
        have hu_ne : u₁ ≠ u₂ := by
          -- Sub-arc containing `u₁`: either `(e₁, 0)` (if `k₁ = 0`) or `(e₁, m₁ - 1)` (if `k₁ + 2 = len₁`)!
          have hu1_sub : ∃ r₁, ∃ hr1 : r₁ + 1 < (angsOf e₁ h1).length,
              u₁ ∈ openArc (circ e₁ h1) ((angsOf e₁ h1)[r₁]'(by omega)) ((angsOf e₁ h1)[r₁ + 1]'hr1) ∧
              (k₁ = 0 ∧ r₁ = 0 ∨ k₁ + 2 = (chains e₁ h1).length ∧ r₁ + 2 = (angsOf e₁ h1).length) := by
            have hlen1 := hangs_len e₁ h1
            rcases hc1 with ⟨hk0, _, rfl⟩ | ⟨hkl, _, rfl⟩
            · have hdp := hδ_props e₁ h1 0 (by omega)
              refine ⟨0, by omega, ⟨θ1 e₁ h1 + trimDelta (circ e₁ h1) ρ, ?_, ?_, rfl⟩, Or.inl ⟨hk0, rfl⟩⟩
              · rw [splitAngles_head]; linarith [hdp.1]
              · have := hdp.2.2.1; rw [splitAngles_head] at this; linarith [hdp.1]
            · have hdp := hδ_props e₁ h1 ((angsOf e₁ h1).length - 2) (by omega)
              have hlast1 : (angsOf e₁ h1)[(angsOf e₁ h1).length - 2 + 1]'(by omega) = θ2 e₁ h1 := by
                have hget : (angsOf e₁ h1)[(angsOf e₁ h1).length - 2 + 1]'(by omega) =
                    (angsOf e₁ h1)[(angsOf e₁ h1).length - 1]'(by omega) := by congr 1; omega
                rw [hget]; exact splitAngles_last _ _ _ _
              refine ⟨(angsOf e₁ h1).length - 2, by omega,
                ⟨θ2 e₁ h1 - trimDelta (circ e₁ h1) ρ, ?_, ?_, rfl⟩, Or.inr ⟨hkl, by omega⟩⟩
              · have := hdp.2.2.1; rw [hlast1] at this; linarith [hdp.1]
              · rw [hlast1]; linarith [hdp.1]
          have hu2_sub : ∃ r₂, ∃ hr2 : r₂ + 1 < (angsOf e₂ h2).length,
              u₂ ∈ openArc (circ e₂ h2) ((angsOf e₂ h2)[r₂]'(by omega)) ((angsOf e₂ h2)[r₂ + 1]'hr2) ∧
              (k₂ = 0 ∧ r₂ = 0 ∨ k₂ + 2 = (chains e₂ h2).length ∧ r₂ + 2 = (angsOf e₂ h2).length) := by
            have hlen2 := hangs_len e₂ h2
            rcases hc2 with ⟨hk0, _, rfl⟩ | ⟨hkl, _, rfl⟩
            · have hdp := hδ_props e₂ h2 0 (by omega)
              refine ⟨0, by omega, ⟨θ1 e₂ h2 + trimDelta (circ e₂ h2) ρ, ?_, ?_, rfl⟩, Or.inl ⟨hk0, rfl⟩⟩
              · rw [splitAngles_head]; linarith [hdp.1]
              · have := hdp.2.2.1; rw [splitAngles_head] at this; linarith [hdp.1]
            · have hdp := hδ_props e₂ h2 ((angsOf e₂ h2).length - 2) (by omega)
              have hlast2 : (angsOf e₂ h2)[(angsOf e₂ h2).length - 2 + 1]'(by omega) = θ2 e₂ h2 := by
                have hget : (angsOf e₂ h2)[(angsOf e₂ h2).length - 2 + 1]'(by omega) =
                    (angsOf e₂ h2)[(angsOf e₂ h2).length - 1]'(by omega) := by congr 1; omega
                rw [hget]; exact splitAngles_last _ _ _ _
              refine ⟨(angsOf e₂ h2).length - 2, by omega,
                ⟨θ2 e₂ h2 - trimDelta (circ e₂ h2) ρ, ?_, ?_, rfl⟩, Or.inr ⟨hkl, by omega⟩⟩
              · have := hdp.2.2.1; rw [hlast2] at this; linarith [hdp.1]
              · rw [hlast2]; linarith [hdp.1]
          obtain ⟨r₁, hr1, hu1o, hcase1⟩ := hu1_sub
          obtain ⟨r₂, hr2, hu2o, hcase2⟩ := hu2_sub
          intro heq_u
          by_cases hsame : e₁ = e₂ ∧ r₁ = r₂
          · rcases hsame with ⟨rfl, rfl⟩
            have hlen5 : 5 ≤ (chains e₁ h1).length := by
              have hcl := hchain_len e₁ h1; have hal := hangs_len e₁ h1
              have := Nat.mul_le_mul (show 1 ≤ (angsOf e₁ h1).length - 1 by omega) (show 5 ≤ N + 3 by omega)
              omega
            rcases hcase1 with ⟨rfl, _⟩ | ⟨hkl1, _⟩ <;> rcases hcase2 with ⟨rfl, _⟩ | ⟨hkl2, _⟩
            · rcases hne with h | h; exact h rfl; exact h rfl
            · rcases hc1 with ⟨_, hw1a, _⟩ | ⟨hkl', _, _⟩
              · rcases hc2 with ⟨hk0', _, _⟩ | ⟨_, hw2b, _⟩
                · omega
                · exact (circ e₁ h1).pt_ne_of_lt_two_pi (hθ_lt e₁ h1) (hθ_span e₁ h1) (hw1a.symm.trans hw2b)
              · omega
            · rcases hc2 with ⟨_, hw2a, _⟩ | ⟨hkl', _, _⟩
              · rcases hc1 with ⟨hk0', _, _⟩ | ⟨_, hw1b, _⟩
                · omega
                · exact (circ e₁ h1).pt_ne_of_lt_two_pi (hθ_lt e₁ h1) (hθ_span e₁ h1) (hw2a.symm.trans hw1b)
              · omega
            · rcases hne with h | h; exact h rfl; exact h (by omega)
          · have hor : e₁ ≠ e₂ ∨ r₁ ≠ r₂ := by by_contra h; push Not at h; exact hsame h
            exact Set.disjoint_left.mp (hsub_disj e₁ h1 r₁ hr1 e₂ h2 r₂ hr2 hor) hu1o (heq_u ▸ hu2o)
        exact absurd hp2 (Set.disjoint_left.mp (openSeg_radial_disjoint hρ_pos hu1 hu2 hu_ne) hp1)
      · rw [ha2, hb2] at hp2
        have := htrim_open_out e₂ h2 r₂ hr2 j₂ hj2 p hp2 w₁ (Finset.mem_union_left _ hw1Q); linarith
      · rw [hseg2] at hp2
        have hd2 := openSeg_annulus_distSq hρ_pos hcos2 hp2
        have hne_w : w₁ ≠ w₂ := fun h => hI_notQ w₂ hw2I (h ▸ hw1Q)
        have := hballs_disj w₁ (Finset.mem_union_left _ hw1Q) w₂ (Finset.mem_union_right _ hw2I) hne_w p (le_of_lt hd1.2)
        linarith
      · rw [ha2, hb2] at hp2
        have hne2 := (hseg_class e₂ h2 k₂ hk2).1; rw [ha2, hb2] at hne2
        have hd2 := openSeg_chord_distSq_lt (distSq2_annPt w₂ (ρ / 2) _) (distSq2_annPt w₂ (ρ / 2) _) hne2 hp2
        have hne_w : w₁ ≠ w₂ := fun h => hI_notQ w₂ hw2I (h ▸ hw1Q)
        have := hballs_disj w₁ (Finset.mem_union_left _ hw1Q) w₂ (Finset.mem_union_right _ hw2I) hne_w p (le_of_lt hd1.2)
        linarith [hρ2_pos, hρ2_4]
    · -- Class 2 (`e₁, k₁` trimmed chord on `(e₁, r₁, j₁)`): `ρ² < distSq2 p w` for ALL `w ∈ S_pts`!
      rw [ha1, hb1] at hp1
      rcases (hseg_class e₂ h2 k₂ hk2).2 with
        ⟨w₂, hw2Q, u₂, hu2, hseg2, _⟩ | ⟨r₂, hr2, j₂, hj2, hk2_pos, _, hq2_eq, hj2_eq, ha2, hb2⟩ |
        ⟨w₂, hw2I, _, _, _, _, _, _, hcos2, hseg2, _⟩ | ⟨w₂, hw2I, _, _, _, ha2, hb2⟩
      · rw [hseg2] at hp2
        have hd2 := openSeg_radial_distSq hρ_pos hu2 hp2
        have := htrim_open_out e₁ h1 r₁ hr1 j₁ hj1 p hp1 w₂ (Finset.mem_union_left _ hw2Q); linarith
      · rw [ha2, hb2] at hp2
        by_cases hsame : e₁ = e₂ ∧ r₁ = r₂
        · rcases hsame with ⟨rfl, rfl⟩
          have hj_ne : j₁ ≠ j₂ := by
            intro hjj
            have hdiv1 := Nat.div_add_mod (k₁ - 1) (N + 3)
            have hdiv2 := Nat.div_add_mod (k₂ - 1) (N + 3)
            have hkm : k₁ - 1 = k₂ - 1 := by
              rw [← hdiv1, ← hdiv2, ← hq1_eq, ← hq2_eq, ← hj1_eq, ← hj2_eq, hjj]
            rcases hne with h | h; exact h rfl; omega
          have hhp := hh_props e₁ h1 r₁ hr1
          have hdp := hδ_props e₁ h1 r₁ hr1
          obtain ⟨ha', _, hb'⟩ := hang_bounds e₁ h1 r₁ hr1
          unfold trimmedPt at hp1 hp2
          rcases lt_or_gt_of_ne hj_ne with hlt | hgt
          · exact False.elim (Set.disjoint_left.mp (circle2_chords_disjoint_same (circ e₁ h1)
              (by push_cast; linarith [hhp.1])
              (by push_cast; linarith [hhp.1])
              (by have : ((j₁ + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast (show j₁ + 1 ≤ j₂ by omega)
                  linarith [mul_le_mul_of_nonneg_right this (le_of_lt hhp.1)])
              (by have hle : ((j₂ + 1 : ℕ) : ℝ) - (j₁ : ℝ) ≤ (N : ℝ) := by
                    have : ((j₂ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show j₂ + 1 ≤ N by omega)
                    linarith [Nat.cast_nonneg (α := ℝ) j₁]
                  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hhp.1)
                  have hNh : (N : ℝ) * (((angsOf e₁ h1)[r₁ + 1]'hr1 - (angsOf e₁ h1)[r₁]'(by omega) - 2 * trimDelta (circ e₁ h1) ρ) / (N : ℝ)) =
                      (angsOf e₁ h1)[r₁ + 1]'hr1 - (angsOf e₁ h1)[r₁]'(by omega) - 2 * trimDelta (circ e₁ h1) ρ := by exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
                  linarith [hθ_span e₁ h1, hdp.1])) hp1 hp2)
          · exact False.elim (Set.disjoint_left.mp (circle2_chords_disjoint_same (circ e₁ h1)
              (by push_cast; linarith [hhp.1])
              (by push_cast; linarith [hhp.1])
              (by have : ((j₂ + 1 : ℕ) : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast (show j₂ + 1 ≤ j₁ by omega)
                  linarith [mul_le_mul_of_nonneg_right this (le_of_lt hhp.1)])
              (by have hle : ((j₁ + 1 : ℕ) : ℝ) - (j₂ : ℝ) ≤ (N : ℝ) := by
                    have : ((j₁ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show j₁ + 1 ≤ N by omega)
                    linarith [Nat.cast_nonneg (α := ℝ) j₂]
                  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hhp.1)
                  have hNh : (N : ℝ) * (((angsOf e₁ h1)[r₁ + 1]'hr1 - (angsOf e₁ h1)[r₁]'(by omega) - 2 * trimDelta (circ e₁ h1) ρ) / (N : ℝ)) =
                      (angsOf e₁ h1)[r₁ + 1]'hr1 - (angsOf e₁ h1)[r₁]'(by omega) - 2 * trimDelta (circ e₁ h1) ρ := by exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
                  linarith [hθ_span e₁ h1, hdp.1])) hp2 hp1)
        · -- Different sub-arcs: `p` is within `η / 3` of both disjoint trimmed closed arcs (which are `≥ η` apart)!
          obtain ⟨p₁, hp1a, hd1, _⟩ := (htrimmed_ball_prop e₁ h1 r₁ hr1 j₁ hj1 p (openSeg_subset_closedSeg _ _ hp1)).1
          obtain ⟨p₂, hp2a, hd2, _⟩ := (htrimmed_ball_prop e₂ h2 r₂ hr2 j₂ hj2 p (openSeg_subset_closedSeg _ _ hp2)).1
          have hne_or : e₁ ≠ e₂ ∨ r₁ ≠ r₂ := by
            by_contra h; push Not at h; exact hsame h
          have hfar := htrim_far e₁ h1 r₁ hr1 e₂ h2 r₂ hr2 hne_or p₁ hp1a p₂ hp2a
          have htri := sqrt_distSq2_triangle p₁ p p₂
          have hsym : distSq2 p₁ p = distSq2 p p₁ := by unfold distSq2 normSq2 sub2; ring
          rw [hsym] at htri; linarith
      · rw [hseg2] at hp2
        have hd2 := openSeg_annulus_distSq hρ_pos hcos2 hp2
        have := htrim_open_out e₁ h1 r₁ hr1 j₁ hj1 p hp1 w₂ (Finset.mem_union_right _ hw2I); linarith
      · rw [ha2, hb2] at hp2
        have hne2 := (hseg_class e₂ h2 k₂ hk2).1; rw [ha2, hb2] at hne2
        have hd2 := openSeg_chord_distSq_lt (distSq2_annPt w₂ (ρ / 2) _) (distSq2_annPt w₂ (ρ / 2) _) hne2 hp2
        have := htrim_open_out e₁ h1 r₁ hr1 j₁ hj1 p hp1 w₂ (Finset.mem_union_right _ hw2I)
        linarith [hρ2_pos, hρ2_4]
    · -- Class 3 (`e₁, k₁` annulus at `w₁ ∈ I_pts`): `(ρ/2)² < distSq2 p w₁ < ρ²`
      rw [hseg1] at hp1
      have hd1 := openSeg_annulus_distSq hρ_pos hcos1 hp1
      rcases (hseg_class e₂ h2 k₂ hk2).2 with
        ⟨w₂, hw2Q, u₂, hu2, hseg2, _⟩ | ⟨r₂, hr2, j₂, hj2, _, _, _, _, ha2, hb2⟩ |
        ⟨w₂, hw2I, hm2, γ₂, φ2a, φ2b, h2a, h2b, hcos2, hseg2, hc2⟩ | ⟨w₂, hw2I, _, _, _, ha2, hb2⟩
      · rw [hseg2] at hp2
        have hd2 := openSeg_radial_distSq hρ_pos hu2 hp2
        have hne_w : w₁ ≠ w₂ := fun h => hI_notQ w₁ hw1I (h ▸ hw2Q)
        have := hballs_disj w₁ (Finset.mem_union_right _ hw1I) w₂ (Finset.mem_union_left _ hw2Q) hne_w p (le_of_lt hd1.2)
        linarith
      · rw [ha2, hb2] at hp2
        have := htrim_open_out e₂ h2 r₂ hr2 j₂ hj2 p hp2 w₁ (Finset.mem_union_right _ hw1I); linarith
      · rw [hseg2] at hp2
        have hd2 := openSeg_annulus_distSq hρ_pos hcos2 hp2
        have hww : w₁ = w₂ := by
          by_contra hne_w
          have := hballs_disj w₁ (Finset.mem_union_right _ hw1I) w₂ (Finset.mem_union_right _ hw2I) hne_w p (le_of_lt hd1.2)
          linarith
        subst hww
        have hsp := hinner_spec w₁ hw1I
        have hsep : Real.cos (γ₁ - γ₂) ≤ Real.cos (2 * εOf w₁) := by
          rcases hc1 with ⟨hr1, hi1, rfl⟩ | ⟨hr1, hi1, rfl⟩ <;> rcases hc2 with ⟨hr2, hi2, rfl⟩ | ⟨hr2, hi2, rfl⟩
          · have he_ne : (⟨e₁, h1⟩ : {e : Sym2 Q // e ∈ G.edgeFinset}) ≠ ⟨e₂, h2⟩ := by
              intro heq; have he12 : e₁ = e₂ := congrArg Subtype.val heq; subst he12
              have hdiv1 := Nat.div_add_mod (k₁ - 1) (N + 3)
              have hdiv2 := Nat.div_add_mod (k₂ - 1) (N + 3)
              have hk1p : 0 < k₁ := by
                by_contra h
                have hk0 : k₁ = 0 := by omega
                subst hk0; simp at hr1; omega
              have hk2p : 0 < k₂ := by
                by_contra h
                have hk0 : k₂ = 0 := by omega
                subst hk0; simp at hr2; omega
              have hq_eq : (k₁ - 1) / (N + 3) = (k₂ - 1) / (N + 3) := by omega
              have hkm : k₁ - 1 = k₂ - 1 := by rw [← hdiv1, ← hdiv2, hq_eq, hr1, hr2]
              rcases hne with h | h; exact h rfl; omega
            exact (hsp.2.2.2.1 _ hm1 _ hm2 he_ne).1
          · exact hsp.2.2.2.2.1 _ hm1 _ hm2
          · rw [← Real.cos_neg, neg_sub]; exact hsp.2.2.2.2.1 _ hm2 _ hm1
          · have he_ne : (⟨e₁, h1⟩ : {e : Sym2 Q // e ∈ G.edgeFinset}) ≠ ⟨e₂, h2⟩ := by
              intro heq; have he12 : e₁ = e₂ := congrArg Subtype.val heq; subst he12
              have hdiv1 := Nat.div_add_mod (k₁ - 1) (N + 3)
              have hdiv2 := Nat.div_add_mod (k₂ - 1) (N + 3)
              have hk1p : 0 < k₁ := by
                by_contra h
                have hk0 : k₁ = 0 := by omega
                subst hk0; simp at hr1
              have hk2p : 0 < k₂ := by
                by_contra h
                have hk0 : k₂ = 0 := by omega
                subst hk0; simp at hr2
              have hq_eq : (k₁ - 1) / (N + 3) = (k₂ - 1) / (N + 3) := by omega
              have hkm : k₁ - 1 = k₂ - 1 := by rw [← hdiv1, ← hdiv2, hq_eq, hr1, hr2]
              rcases hne with h | h; exact h rfl; omega
            exact (hsp.2.2.2.1 _ hm1 _ hm2 he_ne).2
        have hdisj := closedSeg_annulus_disjoint (w := w₁) (r₁ := ρ / 2) (r₂ := ρ)
          (by linarith) hρ_pos hsp.1 (by linarith [hsp.2.1, Real.pi_pos]) h1a h1b h2a h2b hsep
        exact absurd (openSeg_subset_closedSeg _ _ hp2)
          (Set.disjoint_left.mp hdisj (openSeg_subset_closedSeg _ _ hp1))
      · rw [ha2, hb2] at hp2
        have hne2 := (hseg_class e₂ h2 k₂ hk2).1; rw [ha2, hb2] at hne2
        have hd2 := openSeg_chord_distSq_lt (distSq2_annPt w₂ (ρ / 2) _) (distSq2_annPt w₂ (ρ / 2) _) hne2 hp2
        by_cases hww : w₁ = w₂
        · subst hww; linarith
        · have := hballs_disj w₁ (Finset.mem_union_right _ hw1I) w₂ (Finset.mem_union_right _ hw2I) hww p (le_of_lt hd1.2)
          linarith [hρ2_pos, hρ2_4]
    · -- Class 4 (`e₁, k₁` inner chord at `w₁ ∈ I_pts`): `distSq2 p w₁ < (ρ/2)²`
      rw [ha1, hb1] at hp1
      have hne1 := (hseg_class e₁ h1 k₁ hk1).1; rw [ha1, hb1] at hne1
      have hd1 := openSeg_chord_distSq_lt (distSq2_annPt w₁ (ρ / 2) _) (distSq2_annPt w₁ (ρ / 2) _) hne1 hp1
      rcases (hseg_class e₂ h2 k₂ hk2).2 with
        ⟨w₂, hw2Q, u₂, hu2, hseg2, _⟩ | ⟨r₂, hr2, j₂, hj2, _, _, _, _, ha2, hb2⟩ |
        ⟨w₂, hw2I, _, _, _, _, _, _, hcos2, hseg2, _⟩ | ⟨w₂, hw2I, hm2, hrem2, hidx2, ha2, hb2⟩
      · rw [hseg2] at hp2
        have hd2 := openSeg_radial_distSq hρ_pos hu2 hp2
        have hne_w : w₁ ≠ w₂ := fun h => hI_notQ w₁ hw1I (h ▸ hw2Q)
        have := hballs_disj w₁ (Finset.mem_union_right _ hw1I) w₂ (Finset.mem_union_left _ hw2Q) hne_w p (by linarith [hρ2_pos, hρ2_4])
        linarith
      · rw [ha2, hb2] at hp2
        have := htrim_open_out e₂ h2 r₂ hr2 j₂ hj2 p hp2 w₁ (Finset.mem_union_right _ hw1I)
        linarith [hρ2_pos, hρ2_4]
      · rw [hseg2] at hp2
        have hd2 := openSeg_annulus_distSq hρ_pos hcos2 hp2
        by_cases hww : w₁ = w₂
        · subst hww; linarith
        · have := hballs_disj w₁ (Finset.mem_union_right _ hw1I) w₂ (Finset.mem_union_right _ hw2I) hww p (by linarith [hρ2_pos, hρ2_4])
          linarith
      · rw [ha2, hb2] at hp2
        have hne2 := (hseg_class e₂ h2 k₂ hk2).1; rw [ha2, hb2] at hne2
        have hd2 := openSeg_chord_distSq_lt (distSq2_annPt w₂ (ρ / 2) _) (distSq2_annPt w₂ (ρ / 2) _) hne2 hp2
        have hww : w₁ = w₂ := by
          by_contra hne_w
          have := hballs_disj w₁ (Finset.mem_union_right _ hw1I) w₂ (Finset.mem_union_right _ hw2I) hne_w p (by linarith [hρ2_pos, hρ2_4])
          linarith [hρ2_pos, hρ2_4]
        subst hww
        have he_ne : e₁ ≠ e₂ := by
          intro heq; subst heq
          have hdiv1 := Nat.div_add_mod (k₁ - 1) (N + 3)
          have hdiv2 := Nat.div_add_mod (k₂ - 1) (N + 3)
          have hk1p : 0 < k₁ := by
            by_contra h
            have hk0 : k₁ = 0 := by omega
            subst hk0; simp at hrem1
          have hk2p : 0 < k₂ := by
            by_contra h
            have hk0 : k₂ = 0 := by omega
            subst hk0; simp at hrem2
          have hq_eq : (k₁ - 1) / (N + 3) = (k₂ - 1) / (N + 3) := by omega
          have hkm : k₁ - 1 = k₂ - 1 := by rw [← hdiv1, ← hdiv2, hq_eq, hrem1, hrem2]
          rcases hne with h | h; exact h rfl; omega
        exact ⟨w₁, hw1I, hm1, hm2, he_ne, ha1, hb1, ha2, hb2⟩
  -- H6: `hnonpar` (immediate from `hinter_only_inner` + `circle2_chords_nonpar`!)
  exact hinter_only_inner

set_option maxHeartbeats 800000 in
private lemma circ_finish {Q : Finset P2} {G : SimpleGraph Q} [DecidableRel G.Adj]
    {𝒞 : Finset Circle2}
    {circ : ∀ e ∈ G.edgeFinset, Circle2}
    (hcirc_mem : ∀ e (he : e ∈ G.edgeFinset), circ e he ∈ 𝒞)
    {θ1 θ2 : ∀ e ∈ G.edgeFinset, ℝ}
    (hθ_lt : ∀ e (he : e ∈ G.edgeFinset), θ1 e he < θ2 e he)
    (hθ_span : ∀ e (he : e ∈ G.edgeFinset), θ2 e he - θ1 e he < 2 * Real.pi)
    (hends : ∀ e (he : e ∈ G.edgeFinset),
      ∃ u v : Q, e = s(u, v) ∧
        (circ e he).pt (θ1 e he) = u.1 ∧ (circ e he).pt (θ2 e he) = v.1)
    (d : CircData Q G 𝒞 circ θ1 θ2)
    (hdisj_same : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset),
      e₁ ≠ e₂ → circ e₁ h1 = circ e₂ h2 →
      Disjoint (openArc (circ e₁ h1) (θ1 e₁ h1) (θ2 e₁ h1))
               (openArc (circ e₂ h2) (θ1 e₂ h2) (θ2 e₂ h2))) :
    (G.edgeFinset.card : ℝ) ^ 3 ≤
      64 * (Q.card : ℝ) ^ 2 * (𝒞.card : ℝ) ^ 2 + 64 * (Q.card : ℝ) ^ 3 := by
  have hi := circ_mk_int_props hcirc_mem hθ_lt hθ_span hends d
  have hseg_class := circ_mk_seg_class hcirc_mem hθ_lt hθ_span hends d hi
  have ⟨hno_Q_on_seg, hno_vert_on_seg⟩ := circ_mk_no_vert hcirc_mem hθ_lt hθ_span hends d hi hseg_class
  have hinter_only_inner := circ_mk_inter_only_inner hcirc_mem hθ_lt hθ_span hends d hi hseg_class
  classical
  rcases d with ⟨I_pts, hI_notQ, ρ, η, N, hρ_pos, hη_pos, hN2, edgeAt, hedgeAt_mem, idxAt,
    εOf, φinOf, φoutOf, β'Of, hsub_no_S, hsub_disj, hsub_end_mem_S, hρ_sep, hρ_rad, hδ_props,
    hnonEnd_far, htrim_far, hh_props, hidxAt_spec, hidxAt_uniq, hinner_spec⟩
  let S_pts : Finset P2 := Q ∪ I_pts
  let angsOf : ∀ e (he : e ∈ G.edgeFinset), List ℝ :=
    fun e he => splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he)
  have hangs_len : ∀ e (he : e ∈ G.edgeFinset), 2 ≤ (angsOf e he).length :=
    fun e he => splitAngles_len I_pts (circ e he) (θ1 e he) (θ2 e he)
  have hang_getD : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r < (angsOf e he).length),
      (angsOf e he).getD r 0 = (angsOf e he)[r]'hr := fun e he r hr => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
  have hang_bounds : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      θ1 e he ≤ (angsOf e he)[r]'(Nat.lt_of_succ_lt hr) ∧
      (angsOf e he)[r]'(Nat.lt_of_succ_lt hr) < (angsOf e he)[r + 1]'hr ∧
      (angsOf e he)[r + 1]'hr ≤ θ2 e he := by
    intro e he r hr
    have hlt := splitAngles_strict I_pts (circ e he) (hθ_lt e he) hr
    have h1 : θ1 e he ≤ (angsOf e he)[r]'(Nat.lt_of_succ_lt hr) := by
      by_cases hr0 : r = 0
      · subst hr0; exact le_of_eq (splitAngles_head I_pts (circ e he) (θ1 e he) (θ2 e he)).symm
      · exact le_of_lt (splitAngles_mem_mid I_pts (circ e he) (by omega) hr).1
    have h2 : (angsOf e he)[r + 1]'hr ≤ θ2 e he := by
      by_cases hlast : r + 1 + 1 = (angsOf e he).length
      · have hget : (angsOf e he)[r + 1]'hr = (angsOf e he)[(angsOf e he).length - 1]'(by omega) := by
          congr 1; omega
        rw [hget]; exact le_of_eq (splitAngles_last I_pts (circ e he) (θ1 e he) (θ2 e he))
      · have hr' : r + 1 + 1 < (angsOf e he).length := by omega
        exact le_of_lt (splitAngles_mem_mid I_pts (circ e he) (by omega) hr').2.1
    exact ⟨h1, hlt, h2⟩
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
  have hρ2_4 : (ρ / 2) ^ 2 = ρ ^ 2 / 4 := by ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let outerIn (w : P2) (e : {e : Sym2 Q // e ∈ G.edgeFinset}) : P2 :=
    (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 - trimDelta (circ e.1 e.2) ρ)
  let outerOut (w : P2) (e : {e : Sym2 Q // e ∈ G.edgeFinset}) : P2 :=
    (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 + trimDelta (circ e.1 e.2) ρ)
  let pinFn (e : Sym2 Q) (he : e ∈ G.edgeFinset) (r : ℕ) : P2 :=
    let w := (circ e he).pt ((angsOf e he).getD r 0)
    annPt w (ρ / 2) (φinOf w ⟨e, he⟩)
  let poutFn (e : Sym2 Q) (he : e ∈ G.edgeFinset) (r : ℕ) : P2 :=
    let w := (circ e he).pt ((angsOf e he).getD r 0)
    annPt w (ρ / 2) (β'Of w ⟨e, he⟩)
  let chains : ∀ e ∈ G.edgeFinset, List P2 := fun e he =>
    arcChain (circ e he) (angsOf e he) (trimDelta (circ e he) ρ) N (pinFn e he) (poutFn e he)
  have hδ_props : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      let C := circ e he
      let δ := trimDelta C ρ
      let a := (angsOf e he)[r]'(Nat.lt_of_succ_lt hr)
      let b := (angsOf e he)[r + 1]'hr
      0 < δ ∧ δ < Real.pi / 6 ∧ 4 * δ < b - a ∧ 4 * δ < 2 * Real.pi - (b - a) ∧
      4 * C.radius ^ 2 * Real.sin (δ / 2) ^ 2 = ρ ^ 2 := hδ_props
  have hh_props : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      let C := circ e he
      let δ := trimDelta C ρ
      let a := (angsOf e he)[r]'(Nat.lt_of_succ_lt hr)
      let b := (angsOf e he)[r + 1]'hr
      let h := (b - a - 2 * δ) / (N : ℝ)
      0 < h ∧ h < Real.pi / 3 ∧ h < 2 * (Real.sin (3 * δ / 2) - Real.sin (δ / 2)) ∧
      C.radius * h < η / 3 ∧ C.radius * h < ρ := hh_props
  have hinner_spec : ∀ w (_ : w ∈ I_pts),
      0 < εOf w ∧ εOf w ≤ Real.pi / 6 ∧
      (∀ e ∈ edgeAt w,
        annPt w ρ (φinOf w e) = (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 - trimDelta (circ e.1 e.2) ρ) ∧
        annPt w ρ (φoutOf w e) = (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 + trimDelta (circ e.1 e.2) ρ) ∧
        |β'Of w e - φoutOf w e| < εOf w) ∧
      (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, e₁ ≠ e₂ →
        Real.cos (φinOf w e₁ - φinOf w e₂) ≤ Real.cos (2 * εOf w) ∧
        Real.cos (φoutOf w e₁ - φoutOf w e₂) ≤ Real.cos (2 * εOf w)) ∧
      (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w,
        Real.cos (φinOf w e₁ - φoutOf w e₂) ≤ Real.cos (2 * εOf w)) ∧
      (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, ∀ e₃ ∈ edgeAt w, ∀ p : P2,
        p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₁)) (annPt w (ρ / 2) (β'Of w e₁)) →
        p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₂)) (annPt w (ρ / 2) (β'Of w e₂)) →
        p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₃)) (annPt w (ρ / 2) (β'Of w e₃)) →
        e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃) := hinner_spec
  have hchain_len : ∀ e (he : e ∈ G.edgeFinset), (chains e he).length = ((angsOf e he).length - 1) * (N + 3) := hi.hchain_len
  have hlen : ∀ e (he : e ∈ G.edgeFinset), 2 ≤ (chains e he).length := hi.hlen
  have hends_chain : ∀ e (he : e ∈ G.edgeFinset),
      ∃ u v : Q, e = s(u, v) ∧
        (chains e he).head (by have := hlen e he; intro h; simp [h] at this) = u.1 ∧
        (chains e he).getLast (by have := hlen e he; intro h; simp [h] at this) = v.1 := hi.hends_chain
  have htrimmed_ball_prop : ∀ e (he : e ∈ G.edgeFinset) (q : ℕ) (hq : q + 1 < (angsOf e he).length)
      (j : ℕ) (_ : j < N) (p : P2),
      p ∈ closedSeg (trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N j)
                    (trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N (j + 1)) →
      (∃ p_arc ∈ closedArc (circ e he)
          (((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) + trimDelta (circ e he) ρ)
          (((angsOf e he)[q + 1]'hq) - trimDelta (circ e he) ρ),
        Real.sqrt (distSq2 p p_arc) < η / 3 ∧ Real.sqrt (distSq2 p p_arc) < ρ) ∧
      (∀ w ∈ Q ∪ I_pts,
        p ≠ (circ e he).pt (((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) + trimDelta (circ e he) ρ) →
        p ≠ (circ e he).pt (((angsOf e he)[q + 1]'hq) - trimDelta (circ e he) ρ) →
        ρ ^ 2 < distSq2 p w) := hi.htrimmed_ball_prop
  have htrimmed_endpoints : ∀ e (he : e ∈ G.edgeFinset) (q : ℕ) (hq : q + 1 < (angsOf e he).length),
      trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N 0 =
        (circ e he).pt (((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) + trimDelta (circ e he) ρ) ∧
      trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N N =
        (circ e he).pt (((angsOf e he)[q + 1]'hq) - trimDelta (circ e he) ρ) := hi.htrimmed_endpoints
  have hballs_disj : ∀ w₁ ∈ Q ∪ I_pts, ∀ w₂ ∈ Q ∪ I_pts, w₁ ≠ w₂ →
      ∀ p : P2, distSq2 p w₁ ≤ ρ ^ 2 → ρ ^ 2 < distSq2 p w₂ := hi.hballs_disj
  have hchain_int_cases : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (_ : 0 < k) (hk2 : k + 1 < (chains e he).length),
      let q := (k - 1) / (N + 3)
      let rem := (k - 1) % (N + 3)
      ∃ hq : q + 1 < (angsOf e he).length,
      (rem ≤ N ∧
        (chains e he)[k]'(Nat.lt_of_succ_lt hk2) = trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N rem ∧
        (chains e he)[k]'(Nat.lt_of_succ_lt hk2) ∈ openArc (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) ∧
        (rem = 0 → distSq2 ((chains e he)[k]'(Nat.lt_of_succ_lt hk2)) ((circ e he).pt ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq))) = ρ ^ 2) ∧
        (rem = N → distSq2 ((chains e he)[k]'(Nat.lt_of_succ_lt hk2)) ((circ e he).pt ((angsOf e he)[q + 1]'hq)) = ρ ^ 2) ∧
        (0 < rem → rem < N → ∀ w ∈ Q ∪ I_pts, ρ ^ 2 < distSq2 ((chains e he)[k]'(Nat.lt_of_succ_lt hk2)) w)) ∨
      (rem = N + 1 ∧ q + 1 + 1 < (angsOf e he).length ∧
        let w := (circ e he).pt ((angsOf e he)[q + 1]'hq)
        w ∈ I_pts ∧ ⟨e, he⟩ ∈ edgeAt w ∧ idxAt w ⟨e, he⟩ = q + 1 ∧
        (chains e he)[k]'(Nat.lt_of_succ_lt hk2) = annPt w (ρ / 2) (φinOf w ⟨e, he⟩)) ∨
      (rem = N + 2 ∧ q + 1 + 1 < (angsOf e he).length ∧
        let w := (circ e he).pt ((angsOf e he)[q + 1]'hq)
        w ∈ I_pts ∧ ⟨e, he⟩ ∈ edgeAt w ∧ idxAt w ⟨e, he⟩ = q + 1 ∧
        (chains e he)[k]'(Nat.lt_of_succ_lt hk2) = annPt w (ρ / 2) (β'Of w ⟨e, he⟩)) := hi.hchain_int_cases
  have hint_notQ : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (_ : 0 < k) (hk2 : k + 1 < (chains e he).length),
      (chains e he)[k]'(Nat.lt_of_succ_lt hk2) ∉ Q := hi.hint_notQ
  have hint_inj : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (k₁ k₂ : ℕ) (_ : 0 < k₁) (hk1 : k₁ + 1 < (chains e₁ h1).length)
      (_ : 0 < k₂) (hk2 : k₂ + 1 < (chains e₂ h2).length),
      (chains e₁ h1)[k₁]'(Nat.lt_of_succ_lt hk1) = (chains e₂ h2)[k₂]'(Nat.lt_of_succ_lt hk2) → e₁ = e₂ ∧ k₁ = k₂ := hi.hint_inj
  have hseg_class : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (hk : k + 1 < (chains e he).length),
      let a := (chains e he)[k]'(Nat.lt_of_succ_lt hk)
      let b := (chains e he)[k + 1]'hk
      (a ≠ b) ∧
      ((∃ w ∈ Q, ∃ u : P2, distSq2 u w = ρ ^ 2 ∧ openSeg a b = openSeg w u ∧
          (k = 0 ∧ w = (circ e he).pt (θ1 e he) ∧ u = (circ e he).pt (θ1 e he + trimDelta (circ e he) ρ) ∨
           k + 2 = (chains e he).length ∧ w = (circ e he).pt (θ2 e he) ∧ u = (circ e he).pt (θ2 e he - trimDelta (circ e he) ρ))) ∨
       (∃ q, ∃ hq : q + 1 < (angsOf e he).length, ∃ j, j < N ∧
          0 < k ∧ k + 2 < (chains e he).length ∧ q = (k - 1) / (N + 3) ∧ j = (k - 1) % (N + 3) ∧
          a = trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N j ∧
          b = trimmedPt (circ e he) ((angsOf e he)[q]'(Nat.lt_of_succ_lt hq)) ((angsOf e he)[q + 1]'hq) (trimDelta (circ e he) ρ) N (j + 1)) ∨
       (∃ w ∈ I_pts, ∃ _ : ⟨e, he⟩ ∈ edgeAt w, ∃ γ φ₁ φ₂ : ℝ,
          |φ₁ - γ| < εOf w ∧ |φ₂ - γ| < εOf w ∧
          (1 : ℝ) / 2 < Real.cos (φ₁ - φ₂) ∧
          openSeg a b = openSeg (annPt w ρ φ₁) (annPt w (ρ / 2) φ₂) ∧
          ((k - 1) % (N + 3) = N ∧ (k - 1) / (N + 3) + 1 = idxAt w ⟨e, he⟩ ∧ γ = φinOf w ⟨e, he⟩ ∨
           (k - 1) % (N + 3) = N + 2 ∧ (k - 1) / (N + 3) + 1 = idxAt w ⟨e, he⟩ ∧ γ = φoutOf w ⟨e, he⟩)) ∨
       (∃ w ∈ I_pts, ∃ _ : ⟨e, he⟩ ∈ edgeAt w,
          (k - 1) % (N + 3) = N + 1 ∧ (k - 1) / (N + 3) + 1 = idxAt w ⟨e, he⟩ ∧
          a = annPt w (ρ / 2) (φinOf w ⟨e, he⟩) ∧ b = annPt w (ρ / 2) (β'Of w ⟨e, he⟩))) := hseg_class
  have hno_Q_on_seg : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (hk : k + 1 < (chains e he).length)
      (q : P2), q ∈ Q → q ∉ openSeg ((chains e he)[k]'(Nat.lt_of_succ_lt hk)) ((chains e he)[k + 1]'hk) := hno_Q_on_seg
  have hno_vert_on_seg : ∀ e (he : e ∈ G.edgeFinset) (k : ℕ) (hk : k + 1 < (chains e he).length)
      (e' : Sym2 Q) (he' : e' ∈ G.edgeFinset) (j : ℕ) (hj : j < (chains e' he').length),
      (chains e' he')[j]'hj ∉ openSeg ((chains e he)[k]'(Nat.lt_of_succ_lt hk)) ((chains e he)[k + 1]'hk) := hno_vert_on_seg
  have hinter_only_inner : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (k₁ : ℕ) (hk1 : k₁ + 1 < (chains e₁ h1).length)
      (k₂ : ℕ) (hk2 : k₂ + 1 < (chains e₂ h2).length) (p : P2),
      (e₁ ≠ e₂ ∨ k₁ ≠ k₂) →
      p ∈ openSeg ((chains e₁ h1)[k₁]'(Nat.lt_of_succ_lt hk1)) ((chains e₁ h1)[k₁ + 1]'hk1) →
      p ∈ openSeg ((chains e₂ h2)[k₂]'(Nat.lt_of_succ_lt hk2)) ((chains e₂ h2)[k₂ + 1]'hk2) →
      ∃ w ∈ I_pts, ∃ _ : ⟨e₁, h1⟩ ∈ edgeAt w, ∃ _ : ⟨e₂, h2⟩ ∈ edgeAt w,
        e₁ ≠ e₂ ∧
        (chains e₁ h1)[k₁]'(Nat.lt_of_succ_lt hk1) = annPt w (ρ / 2) (φinOf w ⟨e₁, h1⟩) ∧
        (chains e₁ h1)[k₁ + 1]'hk1 = annPt w (ρ / 2) (β'Of w ⟨e₁, h1⟩) ∧
        (chains e₂ h2)[k₂]'(Nat.lt_of_succ_lt hk2) = annPt w (ρ / 2) (φinOf w ⟨e₂, h2⟩) ∧
        (chains e₂ h2)[k₂ + 1]'hk2 = annPt w (ρ / 2) (β'Of w ⟨e₂, h2⟩) := hinter_only_inner

  have hnonpar : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (k₁ : ℕ) (hk1 : k₁ + 1 < (chains e₁ h1).length)
      (k₂ : ℕ) (hk2 : k₂ + 1 < (chains e₂ h2).length),
      (e₁ ≠ e₂ ∨ k₁ ≠ k₂) →
      (openSeg ((chains e₁ h1)[k₁]'(by omega)) ((chains e₁ h1)[k₁ + 1]'hk1) ∩
       openSeg ((chains e₂ h2)[k₂]'(by omega)) ((chains e₂ h2)[k₂ + 1]'hk2)).Nonempty →
      cross2 (sub2 ((chains e₁ h1)[k₁ + 1]'hk1) ((chains e₁ h1)[k₁]'(by omega)))
             (sub2 ((chains e₂ h2)[k₂ + 1]'hk2) ((chains e₂ h2)[k₂]'(by omega))) ≠ 0 := by
    rintro e₁ h1 e₂ h2 k₁ hk1 k₂ hk2 hne ⟨p, hp1, hp2⟩
    obtain ⟨w, hwI, hm1, hm2, he_ne, ha1, hb1, ha2, hb2⟩ := hinter_only_inner e₁ h1 e₂ h2 k₁ hk1 k₂ hk2 p hne hp1 hp2
    rw [ha1, hb1] at hp1 ⊢; rw [ha2, hb2] at hp2 ⊢
    let Γw : Circle2 := ⟨w, ρ / 2, by linarith⟩
    have hsp := hinner_spec w hwI
    have hpt_ne : ∀ γ₁ γ₂ φ₁ φ₂ : ℝ, |φ₁ - γ₁| < εOf w → |φ₂ - γ₂| < εOf w →
        Real.cos (γ₁ - γ₂) ≤ Real.cos (2 * εOf w) → annPt w (ρ / 2) φ₁ ≠ annPt w (ρ / 2) φ₂ := by
      intro γ₁ γ₂ φ₁ φ₂ ha hb hsep h
      have hdisj := closedSeg_annulus_disjoint (w := w) (r₁ := ρ / 2) (r₂ := ρ / 2)
        (by linarith) (by linarith) hsp.1 (by linarith [hsp.2.1, Real.pi_pos]) ha ha hb hb hsep
      exact Set.disjoint_left.mp hdisj (left_mem_closedSeg _ _) (h ▸ left_mem_closedSeg _ _)
    have hne_sub : (⟨e₁, h1⟩ : {e : Sym2 Q // e ∈ G.edgeFinset}) ≠ ⟨e₂, h2⟩ := fun h => he_ne (congrArg Subtype.val h)
    exact circle2_chords_nonpar Γw (distSq2_annPt _ _ _) (distSq2_annPt _ _ _)
      (distSq2_annPt _ _ _) (distSq2_annPt _ _ _)
      (hpt_ne _ _ _ _ (by simp [hsp.1]) (hsp.2.2.1 _ hm1).2.2 (hsp.2.2.2.2.1 _ hm1 _ hm1))
      (hpt_ne _ _ _ _ (by simp [hsp.1]) (by simp [hsp.1]) (hsp.2.2.2.1 _ hm1 _ hm2 hne_sub).1)
      (hpt_ne _ _ _ _ (by simp [hsp.1]) (hsp.2.2.1 _ hm2).2.2 (hsp.2.2.2.2.1 _ hm1 _ hm2))
      ((hpt_ne _ _ _ _ (by simp [hsp.1]) (hsp.2.2.1 _ hm1).2.2 (hsp.2.2.2.2.1 _ hm2 _ hm1)).symm)
      (hpt_ne _ _ _ _ (hsp.2.2.1 _ hm1).2.2 (hsp.2.2.1 _ hm2).2.2 (hsp.2.2.2.1 _ hm1 _ hm2 hne_sub).2)
      (hpt_ne _ _ _ _ (by simp [hsp.1]) (hsp.2.2.1 _ hm2).2.2 (hsp.2.2.2.2.1 _ hm2 _ hm2))
      ⟨p, hp1, hp2⟩
  -- H7: `hno_triple` (immediate from `hinter_only_inner` + `hinner_spec.2.2.2.2.2`!)
  have hno_triple : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset) e₃ (h3 : e₃ ∈ G.edgeFinset)
      (k₁ : ℕ) (hk1 : k₁ + 1 < (chains e₁ h1).length)
      (k₂ : ℕ) (hk2 : k₂ + 1 < (chains e₂ h2).length)
      (k₃ : ℕ) (hk3 : k₃ + 1 < (chains e₃ h3).length) (p : P2),
      p ∈ openSeg ((chains e₁ h1)[k₁]'(by omega)) ((chains e₁ h1)[k₁ + 1]'hk1) →
      p ∈ openSeg ((chains e₂ h2)[k₂]'(by omega)) ((chains e₂ h2)[k₂ + 1]'hk2) →
      p ∈ openSeg ((chains e₃ h3)[k₃]'(by omega)) ((chains e₃ h3)[k₃ + 1]'hk3) →
      (e₁ = e₂ ∧ k₁ = k₂) ∨ (e₁ = e₃ ∧ k₁ = k₃) ∨ (e₂ = e₃ ∧ k₂ = k₃) := by
    intro e₁ h1 e₂ h2 e₃ h3 k₁ hk1 k₂ hk2 k₃ hk3 p hp1 hp2 hp3
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨h12, h13, h23⟩
    have hor12 : e₁ ≠ e₂ ∨ k₁ ≠ k₂ := by by_cases h : e₁ = e₂; exact Or.inr (h12 h); exact Or.inl h
    have hor13 : e₁ ≠ e₃ ∨ k₁ ≠ k₃ := by by_cases h : e₁ = e₃; exact Or.inr (h13 h); exact Or.inl h
    obtain ⟨w, hwI, hm1, hm2, he12, ha1, hb1, ha2, hb2⟩ := hinter_only_inner e₁ h1 e₂ h2 k₁ hk1 k₂ hk2 p hor12 hp1 hp2
    obtain ⟨w', hw'I, hm1', hm3, he13, ha1', hb1', ha3, hb3⟩ := hinter_only_inner e₁ h1 e₃ h3 k₁ hk1 k₃ hk3 p hor13 hp1 hp3
    have hww : w = w' := by
      by_contra hne_w
      have hne1 := (hseg_class e₁ h1 k₁ hk1).1; rw [ha1, hb1] at hne1
      have hd1 := openSeg_chord_distSq_lt (distSq2_annPt w (ρ / 2) _) (distSq2_annPt w (ρ / 2) _) hne1 (by rwa [ha1, hb1] at hp1)
      have hne3 := (hseg_class e₃ h3 k₃ hk3).1; rw [ha3, hb3] at hne3
      have hd3 := openSeg_chord_distSq_lt (distSq2_annPt w' (ρ / 2) _) (distSq2_annPt w' (ρ / 2) _) hne3 (by rwa [ha3, hb3] at hp3)
      have := hballs_disj w (Finset.mem_union_right _ hwI) w' (Finset.mem_union_right _ hw'I) hne_w p (by linarith [hρ2_pos, hρ2_4])
      linarith [hρ2_pos, hρ2_4]
    subst hww
    rw [ha1, hb1] at hp1; rw [ha2, hb2] at hp2; rw [ha3, hb3] at hp3
    rcases (hinner_spec w hwI).2.2.2.2.2 ⟨e₁, h1⟩ hm1 ⟨e₂, h2⟩ hm2 ⟨e₃, h3⟩ hm3 p hp1 hp2 hp3 with h | h | h
    · exact he12 (congrArg Subtype.val h)
    · exact he13 (congrArg Subtype.val h)
    · have hor23 : e₂ ≠ e₃ ∨ k₂ ≠ k₃ := by by_cases h' : e₂ = e₃; exact Or.inr (h23 h'); exact Or.inl h'
      have he23 : e₂ = e₃ := congrArg Subtype.val h
      obtain ⟨_, _, _, _, hne23, _, _, _, _⟩ := hinter_only_inner e₂ h2 e₃ h3 k₂ hk2 k₃ hk3 p hor23
        (by rwa [ha2, hb2]) (by rwa [ha3, hb3])
      exact hne23 he23
  -- H8: Build finite crossing cover `X` of cardinality `≤ 𝒞.card ^ 2`!
  let Xw (w : P2) : Finset P2 :=
    ((edgeAt w).powersetCard 2).attach.biUnion (fun S =>
      let h2 := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp S.2).2
      let e₁ := h2.choose
      let e₂ := h2.choose_spec.choose
      if h : (openSeg (annPt w (ρ / 2) (φinOf w e₁)) (annPt w (ρ / 2) (β'Of w e₁)) ∩
              openSeg (annPt w (ρ / 2) (φinOf w e₂)) (annPt w (ρ / 2) (β'Of w e₂))).Nonempty
      then {h.choose} else ∅)
  let X : Finset P2 := I_pts.biUnion Xw
  have hX_cover : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset)
      (k₁ : ℕ) (hk1 : k₁ + 1 < (chains e₁ h1).length)
      (k₂ : ℕ) (hk2 : k₂ + 1 < (chains e₂ h2).length) (p : P2),
      (e₁ ≠ e₂ ∨ k₁ ≠ k₂) →
      p ∈ openSeg ((chains e₁ h1)[k₁]'(by omega)) ((chains e₁ h1)[k₁ + 1]'hk1) →
      p ∈ openSeg ((chains e₂ h2)[k₂]'(by omega)) ((chains e₂ h2)[k₂ + 1]'hk2) →
      p ∈ X := by
    intro e₁ h1 e₂ h2 k₁ hk1 k₂ hk2 p hne hp1 hp2
    obtain ⟨w, hwI, hm1, hm2, he_ne, ha1, hb1, ha2, hb2⟩ := hinter_only_inner e₁ h1 e₂ h2 k₁ hk1 k₂ hk2 p hne hp1 hp2
    have hcr := hnonpar e₁ h1 e₂ h2 k₁ hk1 k₂ hk2 hne ⟨p, hp1, hp2⟩
    rw [ha1, hb1] at hp1 hcr; rw [ha2, hb2] at hp2 hcr
    refine Finset.mem_biUnion.mpr ⟨w, hwI, ?_⟩
    have hne_sub : (⟨e₁, h1⟩ : {e : Sym2 Q // e ∈ G.edgeFinset}) ≠ ⟨e₂, h2⟩ := fun h => he_ne (congrArg Subtype.val h)
    have hS_mem : ({⟨e₁, h1⟩, ⟨e₂, h2⟩} : Finset {e : Sym2 Q // e ∈ G.edgeFinset}) ∈ (edgeAt w).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hm1 (Finset.singleton_subset_iff.mpr hm2),
        Finset.card_pair hne_sub⟩
    refine Finset.mem_biUnion.mpr ⟨⟨{⟨e₁, h1⟩, ⟨e₂, h2⟩}, hS_mem⟩, Finset.mem_attach _ _, ?_⟩
    set h2p := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS_mem).2
    set d₁ := h2p.choose
    set d₂ := h2p.choose_spec.choose
    have hpair : ({⟨e₁, h1⟩, ⟨e₂, h2⟩} : Finset _) = {d₁, d₂} := h2p.choose_spec.choose_spec.2
    have hord : (d₁ = ⟨e₁, h1⟩ ∧ d₂ = ⟨e₂, h2⟩) ∨ (d₁ = ⟨e₂, h2⟩ ∧ d₂ = ⟨e₁, h1⟩) := by
      have hd1 : d₁ ∈ ({⟨e₁, h1⟩, ⟨e₂, h2⟩} : Finset _) := by rw [hpair]; simp
      have hd2 : d₂ ∈ ({⟨e₁, h1⟩, ⟨e₂, h2⟩} : Finset _) := by rw [hpair]; simp
      have hne_d : d₁ ≠ d₂ := h2p.choose_spec.choose_spec.1
      rcases Finset.mem_insert.mp hd1 with h | h <;> rcases Finset.mem_insert.mp hd2 with h' | h'
      · exact absurd (h.trans h'.symm) hne_d
      · exact Or.inl ⟨h, Finset.mem_singleton.mp h'⟩
      · exact Or.inr ⟨Finset.mem_singleton.mp h, h'⟩
      · exact absurd ((Finset.mem_singleton.mp h).trans (Finset.mem_singleton.mp h').symm) hne_d
    have hne_inter : (openSeg (annPt w (ρ / 2) (φinOf w d₁)) (annPt w (ρ / 2) (β'Of w d₁)) ∩
        openSeg (annPt w (ρ / 2) (φinOf w d₂)) (annPt w (ρ / 2) (β'Of w d₂))).Nonempty := by
      rcases hord with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
      · rw [hd1, hd2]; exact ⟨p, hp1, hp2⟩
      · rw [hd1, hd2]; exact ⟨p, hp2, hp1⟩
    dsimp only
    split_ifs with h
    · rw [Finset.mem_singleton]
      set q := h.choose
      have hch1 : q ∈ openSeg (annPt w (ρ / 2) (φinOf w d₁)) (annPt w (ρ / 2) (β'Of w d₁)) := h.choose_spec.1
      have hch2 : q ∈ openSeg (annPt w (ρ / 2) (φinOf w d₂)) (annPt w (ρ / 2) (β'Of w d₂)) := h.choose_spec.2
      -- Unique intersection of two non-parallel open segments!
      have huniq : ∀ a₁ b₁ a₂ b₂ p' q' : P2,
          cross2 (sub2 b₁ a₁) (sub2 b₂ a₂) ≠ 0 →
          p' ∈ openSeg a₁ b₁ → p' ∈ openSeg a₂ b₂ →
          q' ∈ openSeg a₁ b₁ → q' ∈ openSeg a₂ b₂ → p' = q' := by
        rintro a₁ b₁ a₂ b₂ p' q' hcr' ⟨t1, _, _, hp1'⟩ ⟨s1, _, _, hp2'⟩ ⟨t2, _, _, hq1'⟩ ⟨s2, _, _, hq2'⟩
        have hx : (t1 - t2) * (b₁.1 - a₁.1) = (s1 - s2) * (b₂.1 - a₂.1) := by
          have h1' := congrArg Prod.fst (hp1'.symm.trans hp2')
          have h2' := congrArg Prod.fst (hq1'.symm.trans hq2')
          dsimp only at h1' h2'; linarith
        have hy : (t1 - t2) * (b₁.2 - a₁.2) = (s1 - s2) * (b₂.2 - a₂.2) := by
          have h1' := congrArg Prod.snd (hp1'.symm.trans hp2')
          have h2' := congrArg Prod.snd (hq1'.symm.trans hq2')
          dsimp only at h1' h2'; linarith
        have hdt : (t1 - t2) * cross2 (sub2 b₁ a₁) (sub2 b₂ a₂) = 0 := by
          unfold cross2 sub2; linear_combination (b₂.2 - a₂.2) * hx - (b₂.1 - a₂.1) * hy
        rcases mul_eq_zero.mp hdt with h | h
        · rw [hp1', hq1', show t1 = t2 by linarith]
        · exact absurd h hcr'
      rcases hord with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
      · rw [hd1] at hch1; rw [hd2] at hch2; exact huniq _ _ _ _ p q hcr hp1 hp2 hch1 hch2
      · rw [hd1] at hch1; rw [hd2] at hch2; exact huniq _ _ _ _ p q hcr hp1 hp2 hch2 hch1
    · exact absurd hne_inter h
  have hX_card_le : X.card ≤ 𝒞.card ^ 2 := by
    have h1 : X.card ≤ ∑ w ∈ I_pts, (Xw w).card := Finset.card_biUnion_le
    have h2 : ∀ w ∈ I_pts, (Xw w).card ≤ (𝒞.filter (fun C => C.mem w)).card.choose 2 := by
      intro w hw
      have hXw_le : (Xw w).card ≤ (edgeAt w).card.choose 2 := by
        calc (Xw w).card
            ≤ ∑ S ∈ ((edgeAt w).powersetCard 2).attach,
                (if h : (openSeg (annPt w (ρ / 2) (φinOf w (Finset.card_eq_two.mp (Finset.mem_powersetCard.mp S.2).2).choose))
                                 (annPt w (ρ / 2) (β'Of w (Finset.card_eq_two.mp (Finset.mem_powersetCard.mp S.2).2).choose)) ∩
                         openSeg (annPt w (ρ / 2) (φinOf w (Finset.card_eq_two.mp (Finset.mem_powersetCard.mp S.2).2).choose_spec.choose))
                                 (annPt w (ρ / 2) (β'Of w (Finset.card_eq_two.mp (Finset.mem_powersetCard.mp S.2).2).choose_spec.choose))).Nonempty
                 then ({h.choose} : Finset P2) else ∅).card := Finset.card_biUnion_le
          _ ≤ ∑ _S ∈ ((edgeAt w).powersetCard 2).attach, 1 := Finset.sum_le_sum (fun S _ => by split_ifs <;> simp)
          _ = (edgeAt w).card.choose 2 := by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_attach, Finset.card_powersetCard]
      -- `edgeAt w` injects into `𝒞.filter (·.mem w)` via `e ↦ circ e.1 e.2` (disjoint open arcs on same circle)!
      have hedge_le : (edgeAt w).card ≤ (𝒞.filter (fun C => C.mem w)).card := by
        refine Finset.card_le_card_of_injOn (fun e => circ e.1 e.2) ?_ ?_
        · intro e he
          rw [Finset.mem_coe, Finset.mem_filter]
          have hwo := hedgeAt_mem w hw e (Finset.mem_coe.mp he)
          refine ⟨hcirc_mem e.1 e.2, ?_⟩
          rcases hwo with ⟨θ, _, _, rfl⟩; exact (circ e.1 e.2).pt_mem θ
        · intro e₁ h1 e₂ h2 heq
          by_contra hne
          have hdisj := hdisj_same e₁.1 e₁.2 e₂.1 e₂.2 (fun h => hne (Subtype.ext h)) heq
          exact Set.disjoint_left.mp hdisj (hedgeAt_mem w hw e₁ (Finset.mem_coe.mp h1))
            (hedgeAt_mem w hw e₂ (Finset.mem_coe.mp h2))
      exact hXw_le.trans (Nat.choose_le_choose 2 hedge_le)
    exact h1.trans ((Finset.sum_le_sum h2).trans (sum_choose_two_circle_inter 𝒞 I_pts))
  -- Step 8: Apply `polygonal_arrangement_crossing_lemma` and bound `X.card ≤ 𝒞.card ^ 2`!
  have hpoly := polygonal_arrangement_crossing_lemma Q G chains hlen hends_chain hint_notQ hint_inj
    (fun e he k hk => (hseg_class e he k hk).1) hno_vert_on_seg hno_Q_on_seg hnonpar hno_triple X hX_cover
  have hXr : (X.card : ℝ) ≤ (𝒞.card : ℝ) ^ 2 := by exact_mod_cast hX_card_le
  have hnn : 0 ≤ 64 * (Q.card : ℝ) ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hXr hnn]



set_option maxHeartbeats 800000 in
/-- **Circular-Arc Simple Crossing Lemma (`JSP-000528` Part 2b):**
If a simple graph `G` on `Q ⊂ ℝ²` has its edges realized by circular arcs `(circ e, θ1 e, θ2 e)`
with `circ e ∈ 𝒞`, endpoints matching `e`, no vertex of `Q` in any open arc, and disjoint open arcs
for distinct edges on the same circle, then
`|E(G)|³ ≤ 64 |Q|² |𝒞|² + 64 |Q|³`. -/
theorem circular_arc_simple_crossing_lemma (Q : Finset P2) (G : SimpleGraph Q) [DecidableRel G.Adj]
    (𝒞 : Finset Circle2)
    (circ : ∀ e ∈ G.edgeFinset, Circle2)
    (hcirc_mem : ∀ e (he : e ∈ G.edgeFinset), circ e he ∈ 𝒞)
    (θ1 θ2 : ∀ e ∈ G.edgeFinset, ℝ)
    (hθ_lt : ∀ e (he : e ∈ G.edgeFinset), θ1 e he < θ2 e he)
    (hθ_span : ∀ e (he : e ∈ G.edgeFinset), θ2 e he - θ1 e he < 2 * Real.pi)
    (hends : ∀ e (he : e ∈ G.edgeFinset),
      ∃ u v : Q, e = s(u, v) ∧
        (circ e he).pt (θ1 e he) = u.1 ∧ (circ e he).pt (θ2 e he) = v.1)
    (hnoQ : ∀ e (he : e ∈ G.edgeFinset) (q : P2), q ∈ Q →
      q ∉ openArc (circ e he) (θ1 e he) (θ2 e he))
    (hdisj_same : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) e₂ (h2 : e₂ ∈ G.edgeFinset),
      e₁ ≠ e₂ → circ e₁ h1 = circ e₂ h2 →
      Disjoint (openArc (circ e₁ h1) (θ1 e₁ h1) (θ2 e₁ h1))
               (openArc (circ e₂ h2) (θ1 e₂ h2) (θ2 e₂ h2))) :
    (G.edgeFinset.card : ℝ) ^ 3 ≤
      64 * (Q.card : ℝ) ^ 2 * (𝒞.card : ℝ) ^ 2 + 64 * (Q.card : ℝ) ^ 3 := by
  classical
  -- Step 1: Collect all pairwise intersections `C_inter` of distinct circles in `𝒞`, and set `I_pts := C_inter \ Q`, `S_pts := Q ∪ I_pts`.
  let C_inter : Finset P2 :=
    (𝒞.powersetCard 2).attach.biUnion (fun S =>
      let h2 := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp S.2).2
      let C₁ := h2.choose
      let C₂ := h2.choose_spec.choose
      let hne := h2.choose_spec.choose_spec.1
      let hp := circle2_inter_le_two C₁ C₂ hne
      ({hp.choose, hp.choose_spec.choose} : Finset P2).filter (fun p => C₁.mem p ∧ C₂.mem p))
  have hC_inter_mem : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → ∀ p : P2, C₁.mem p → C₂.mem p → p ∈ C_inter := by
    intro C₁ hC1 C₂ hC2 hne p hp1 hp2
    have hS_mem : ({C₁, C₂} : Finset Circle2) ∈ 𝒞.powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hC1 (Finset.singleton_subset_iff.mpr hC2),
        Finset.card_pair hne⟩
    refine Finset.mem_biUnion.mpr ⟨⟨{C₁, C₂}, hS_mem⟩, Finset.mem_attach _ _, ?_⟩
    set h2 := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS_mem).2
    set D₁ := h2.choose
    set D₂ := h2.choose_spec.choose
    set hneD := h2.choose_spec.choose_spec.1
    have hpair : ({C₁, C₂} : Finset Circle2) = {D₁, D₂} := h2.choose_spec.choose_spec.2
    have hD1 : D₁.mem p := by
      have : D₁ ∈ ({C₁, C₂} : Finset Circle2) := by rw [hpair]; simp
      rcases Finset.mem_insert.mp this with h | h
      · rw [h]; exact hp1
      · rw [Finset.mem_singleton.mp h]; exact hp2
    have hD2 : D₂.mem p := by
      have : D₂ ∈ ({C₁, C₂} : Finset Circle2) := by rw [hpair]; simp
      rcases Finset.mem_insert.mp this with h | h
      · rw [h]; exact hp1
      · rw [Finset.mem_singleton.mp h]; exact hp2
    have hpD := (circle2_inter_le_two D₁ D₂ hneD).choose_spec.choose_spec p hD1 hD2
    refine Finset.mem_filter.mpr ⟨?_, hD1, hD2⟩
    rcases hpD with h | h <;> simp [h]
  let I_pts : Finset P2 := C_inter \ Q
  let S_pts : Finset P2 := Q ∪ I_pts
  have hI_notQ : ∀ w ∈ I_pts, w ∉ Q := fun w hw => (Finset.mem_sdiff.mp hw).2
  have hC_inter_sub_S : C_inter ⊆ S_pts := by
    intro p hp
    by_cases hpQ : p ∈ Q
    · exact Finset.mem_union_left _ hpQ
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, hpQ⟩)
  -- Step 2: Split each edge's arc at `I_pts` using `splitAngles`.
  let angsOf : ∀ e (he : e ∈ G.edgeFinset), List ℝ :=
    fun e he => splitAngles I_pts (circ e he) (θ1 e he) (θ2 e he)
  have hangs_len : ∀ e (he : e ∈ G.edgeFinset), 2 ≤ (angsOf e he).length :=
    fun e he => splitAngles_len I_pts (circ e he) (θ1 e he) (θ2 e he)
  -- Helper: sub-arc indexing `SubArc` = `(e, he, r, hr)` where `r + 1 < (angsOf e he).length`.
  -- Every sub-arc has endpoints in `S_pts`, `0 < β - α < 2π`, NO point of `S_pts` in its open arc,
  -- and any two distinct sub-arcs have DISJOINT open arcs!
  have hang_getD : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r < (angsOf e he).length),
      (angsOf e he).getD r 0 = (angsOf e he)[r]'hr := fun e he r hr => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]; rfl
  have hang_bounds : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      θ1 e he ≤ (angsOf e he)[r]'(by omega) ∧
      (angsOf e he)[r]'(by omega) < (angsOf e he)[r + 1]'hr ∧
      (angsOf e he)[r + 1]'hr ≤ θ2 e he := by
    intro e he r hr
    have hlt := splitAngles_strict I_pts (circ e he) (hθ_lt e he) hr
    have h1 : θ1 e he ≤ (angsOf e he)[r]'(by omega) := by
      by_cases hr0 : r = 0
      · subst hr0; exact le_of_eq (splitAngles_head I_pts (circ e he) (θ1 e he) (θ2 e he)).symm
      · exact le_of_lt (splitAngles_mem_mid I_pts (circ e he) (by omega) hr).1
    have h2 : (angsOf e he)[r + 1]'hr ≤ θ2 e he := by
      by_cases hlast : r + 1 + 1 = (angsOf e he).length
      · have hget : (angsOf e he)[r + 1]'hr = (angsOf e he)[(angsOf e he).length - 1]'(by omega) := by
          congr 1; omega
        rw [hget]; exact le_of_eq (splitAngles_last I_pts (circ e he) (θ1 e he) (θ2 e he))
      · have hr' : r + 1 + 1 < (angsOf e he).length := by omega
        exact le_of_lt (splitAngles_mem_mid I_pts (circ e he) (by omega) hr').2.1
    exact ⟨h1, hlt, h2⟩
  have hsub_open_sub : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      openArc (circ e he) ((angsOf e he)[r]'(by omega)) ((angsOf e he)[r + 1]'hr) ⊆
        openArc (circ e he) (θ1 e he) (θ2 e he) := by
    rintro e he r hr p ⟨θ, h1, h2, hpt⟩
    obtain ⟨ha, _, hb⟩ := hang_bounds e he r hr
    exact ⟨θ, by linarith, by linarith, hpt⟩
  have hsub_no_S : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length)
      (w : P2), w ∈ S_pts →
      w ∉ openArc (circ e he) ((angsOf e he)[r]'(by omega)) ((angsOf e he)[r + 1]'hr) := by
    intro e he r hr w hw hmem
    rcases Finset.mem_union.mp hw with hwQ | hwI
    · exact hnoQ e he w hwQ (hsub_open_sub e he r hr hmem)
    · exact splitAngles_no_I I_pts (circ e he) (hθ_lt e he) (hθ_span e he) hr hwI hmem
  have hsub_disj : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) (r₁ : ℕ) (hr1 : r₁ + 1 < (angsOf e₁ h1).length)
      e₂ (h2 : e₂ ∈ G.edgeFinset) (r₂ : ℕ) (hr2 : r₂ + 1 < (angsOf e₂ h2).length),
      (e₁ ≠ e₂ ∨ r₁ ≠ r₂) →
      Disjoint
        (openArc (circ e₁ h1) ((angsOf e₁ h1)[r₁]'(by omega)) ((angsOf e₁ h1)[r₁ + 1]'hr1))
        (openArc (circ e₂ h2) ((angsOf e₂ h2)[r₂]'(by omega)) ((angsOf e₂ h2)[r₂ + 1]'hr2)) := by
    intro e₁ h1 r₁ hr1 e₂ h2 r₂ hr2 hne
    rw [Set.disjoint_left]
    intro p hp1 hp2
    by_cases hC : circ e₁ h1 = circ e₂ h2
    · by_cases he : e₁ = e₂
      · subst he
        have hr_ne : r₁ ≠ r₂ := by rcases hne with h | h; exact absurd rfl h; exact h
        rcases hp1 with ⟨t₁, ht1a, ht1b, rfl⟩
        rcases hp2 with ⟨t₂, ht2a, ht2b, hpt⟩
        obtain ⟨ha1, _, hb1⟩ := hang_bounds e₁ h1 r₁ hr1
        obtain ⟨ha2, _, hb2⟩ := hang_bounds e₁ h1 r₂ hr2
        have ht_eq : t₁ = t₂ := by
          by_contra hne_t
          rcases lt_or_gt_of_ne hne_t with hlt | hgt
          · exact (circ e₁ h1).pt_ne_of_lt_two_pi hlt (by linarith [hθ_span e₁ h1]) hpt
          · exact (circ e₁ h1).pt_ne_of_lt_two_pi hgt (by linarith [hθ_span e₁ h1]) hpt.symm
        subst ht_eq
        rcases lt_or_gt_of_ne hr_ne with hlt | hgt
        · have hle : (angsOf e₁ h1)[r₁ + 1]'hr1 ≤ (angsOf e₁ h1)[r₂]'(by omega) := by
            rcases eq_or_lt_of_le (show r₁ + 1 ≤ r₂ by omega) with h | h
            · have heq : (angsOf e₁ h1)[r₁ + 1]'hr1 = (angsOf e₁ h1)[r₂]'(by omega) := by congr 1
              exact le_of_eq heq
            · exact le_of_lt (splitAngles_mono I_pts (circ e₁ h1) (hθ_lt e₁ h1) hr1 (Nat.lt_of_succ_lt hr2) h)
          linarith
        · have hle : (angsOf e₁ h1)[r₂ + 1]'hr2 ≤ (angsOf e₁ h1)[r₁]'(by omega) := by
            rcases eq_or_lt_of_le (show r₂ + 1 ≤ r₁ by omega) with h | h
            · have heq : (angsOf e₁ h1)[r₂ + 1]'hr2 = (angsOf e₁ h1)[r₁]'(by omega) := by congr 1
              exact le_of_eq heq
            · exact le_of_lt (splitAngles_mono I_pts (circ e₁ h1) (hθ_lt e₁ h1) hr2 (Nat.lt_of_succ_lt hr1) h)
          linarith
      · have hdisj := hdisj_same e₁ h1 e₂ h2 he hC
        exact Set.disjoint_left.mp hdisj (hsub_open_sub e₁ h1 r₁ hr1 hp1)
          (hsub_open_sub e₂ h2 r₂ hr2 hp2)
    · have hp_mem1 : (circ e₁ h1).mem p := by rcases hp1 with ⟨t, _, _, rfl⟩; exact (circ e₁ h1).pt_mem t
      have hp_mem2 : (circ e₂ h2).mem p := by rcases hp2 with ⟨t, _, _, rfl⟩; exact (circ e₂ h2).pt_mem t
      have hpS : p ∈ S_pts := hC_inter_sub_S
        (hC_inter_mem (circ e₁ h1) (hcirc_mem e₁ h1) (circ e₂ h2) (hcirc_mem e₂ h2) hC p hp_mem1 hp_mem2)
      exact hsub_no_S e₁ h1 r₁ hr1 p hpS hp1
  have hsub_end_mem_S : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r < (angsOf e he).length),
      (circ e he).pt ((angsOf e he)[r]'hr) ∈ S_pts := by
    intro e he r hr
    by_cases hr0 : r = 0
    · subst hr0
      rw [splitAngles_head]
      rcases hends e he with ⟨u, _, _, hu, _⟩
      rw [hu]; exact Finset.mem_union_left _ u.2
    · by_cases hlast : r + 1 = (angsOf e he).length
      · have hget : (angsOf e he)[r]'hr = (angsOf e he)[(angsOf e he).length - 1]'(by omega) := by
          congr 1; omega
        rw [hget, splitAngles_last]
        rcases hends e he with ⟨_, v, _, _, hv⟩
        rw [hv]; exact Finset.mem_union_left _ v.2
      · have hr' : r + 1 < (angsOf e he).length := by omega
        exact Finset.mem_union_right _ (splitAngles_mem_mid I_pts (circ e he) (by omega) hr').2.2.1
  -- Step 3: Choose a single tiny radius `ρ > 0` satisfying all ball-separation, trim-angle, and non-endpoint-distance constraints!
  let subArcFinset : Finset (Σ e : {e : Sym2 Q // e ∈ G.edgeFinset}, Fin ((angsOf e.1 e.2).length - 1)) :=
    Finset.univ
  -- 3a: Positive separation between distinct points of `S_pts`:
  let S_pairs := (S_pts ×ˢ S_pts).filter (fun pq => pq.1 ≠ pq.2)
  obtain ⟨ρ₁, hρ1_pos, _, hρ1_sep⟩ := exists_pos_lt_finset S_pairs
    (fun pq => Real.sqrt (distSq2 pq.1 pq.2) / 4)
    (fun pq hpq => by
      have hne := (Finset.mem_filter.mp hpq).2
      exact div_pos (Real.sqrt_pos.mpr (distSq2_pos hne)) (by norm_num)) 1 zero_lt_one
  -- 3b: `ρ < C.radius` for every `C ∈ 𝒞`:
  obtain ⟨ρ₂, hρ2_pos, hρ2_lt, hρ2_rad⟩ := exists_pos_lt_finset 𝒞
    (fun C => C.radius) (fun C _ => C.radius_pos) ρ₁ hρ1_pos
  -- 3c: `4 * trimDelta C ρ < min (β - α) (2π - (β - α))` and `trimDelta C ρ < π / 6` for every sub-arc:
  obtain ⟨ρ₃, hρ3_pos, hρ3_lt, hρ3_trim⟩ := exists_pos_lt_finset subArcFinset
    (fun σ =>
      let C := circ σ.1.1 σ.1.2
      let a := (angsOf σ.1.1 σ.1.2)[σ.2.1]'(by have := σ.2.2; omega)
      let b := (angsOf σ.1.1 σ.1.2)[σ.2.1 + 1]'(by have := σ.2.2; omega)
      let B := min ((b - a) / 4) ((2 * Real.pi - (b - a)) / 4)
      2 * C.radius * Real.sin (min (Real.pi / 12) (B / 2)))
    (fun σ _ => by
      dsimp only
      obtain ⟨ha, hab, hb⟩ := hang_bounds σ.1.1 σ.1.2 σ.2.1 (by have := σ.2.2; omega)
      have hspan := hθ_span σ.1.1 σ.1.2
      set B := min (((angsOf σ.1.1 σ.1.2)[σ.2.1 + 1]'(by have := σ.2.2; omega) -
                     (angsOf σ.1.1 σ.1.2)[σ.2.1]'(by have := σ.2.2; omega)) / 4)
                   ((2 * Real.pi - ((angsOf σ.1.1 σ.1.2)[σ.2.1 + 1]'(by have := σ.2.2; omega) -
                     (angsOf σ.1.1 σ.1.2)[σ.2.1]'(by have := σ.2.2; omega))) / 4)
      have hB : 0 < B := lt_min (by linarith) (by linarith)
      have hm0 : 0 < min (Real.pi / 12) (B / 2) := lt_min (by positivity) (by linarith)
      have hm_lt : min (Real.pi / 12) (B / 2) < Real.pi := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
      exact mul_pos (mul_pos zero_lt_two (circ σ.1.1 σ.1.2).radius_pos) (Real.sin_pos_of_pos_of_lt_pi hm0 hm_lt))
    ρ₂ hρ2_pos
  -- 3d: For every sub-arc `σ` and every `w ∈ S_pts` NOT equal to either endpoint of `σ`, `2ρ < dist(w, closedArc σ)`:
  let nonEndPairs := (subArcFinset ×ˢ S_pts).filter (fun σw =>
    let C := circ σw.1.1.1 σw.1.1.2
    let a := (angsOf σw.1.1.1 σw.1.1.2)[σw.1.2.1]'(by have := σw.1.2.2; omega)
    let b := (angsOf σw.1.1.1 σw.1.1.2)[σw.1.2.1 + 1]'(by have := σw.1.2.2; omega)
    σw.2 ≠ C.pt a ∧ σw.2 ≠ C.pt b)
  have hnonEnd_notMem : ∀ σw ∈ nonEndPairs,
      σw.2 ∉ closedArc (circ σw.1.1.1 σw.1.1.2)
        ((angsOf σw.1.1.1 σw.1.1.2)[σw.1.2.1]'(by have := σw.1.2.2; omega))
        ((angsOf σw.1.1.1 σw.1.1.2)[σw.1.2.1 + 1]'(by have := σw.1.2.2; omega)) := by
    rintro σw hmem ⟨θ, h1, h2, hpt⟩
    rcases Finset.mem_filter.mp hmem with ⟨hprod, hne1, hne2⟩
    have hwS : σw.2 ∈ S_pts := (Finset.mem_product.mp hprod).2
    rcases eq_or_lt_of_le h1 with h1' | h1'
    · exact hne1 (h1' ▸ hpt)
    · rcases eq_or_lt_of_le h2 with h2' | h2'
      · exact hne2 (h2'.symm ▸ hpt)
      · exact hsub_no_S σw.1.1.1 σw.1.1.2 σw.1.2.1 (by have := σw.1.2.2; omega) σw.2 hwS ⟨θ, h1', h2', hpt⟩
  have hnonEnd_dist : ∀ σw ∈ nonEndPairs, ∃ d : ℝ, 0 < d ∧
      ∀ p ∈ closedArc (circ σw.1.1.1 σw.1.1.2)
        ((angsOf σw.1.1.1 σw.1.1.2)[σw.1.2.1]'(by have := σw.1.2.2; omega))
        ((angsOf σw.1.1.1 σw.1.1.2)[σw.1.2.1 + 1]'(by have := σw.1.2.2; omega)),
      d ≤ distSq2 p σw.2 := fun σw hmem =>
    closedArc_distSq_pos_of_notMem _ (le_of_lt (hang_bounds σw.1.1.1 σw.1.1.2 σw.1.2.1
      (by have := σw.1.2.2; omega)).2.1) (hnonEnd_notMem σw hmem)
  obtain ⟨ρ, hρ_pos, hρ_lt3, hρ_nonEnd⟩ := exists_pos_lt_finset nonEndPairs.attach
    (fun σw => Real.sqrt (hnonEnd_dist σw.1 σw.2).choose / 3)
    (fun σw _ => div_pos (Real.sqrt_pos.mpr (hnonEnd_dist σw.1 σw.2).choose_spec.1) (by norm_num))
    ρ₃ hρ3_pos
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
  have hρ2_4 : (ρ / 2) ^ 2 = ρ ^ 2 / 4 := by ring
  -- Collect clean properties of `ρ`:
  have hρ_sep : ∀ w₁ ∈ S_pts, ∀ w₂ ∈ S_pts, w₁ ≠ w₂ → 4 * ρ < Real.sqrt (distSq2 w₁ w₂) := by
    intro w₁ h1 w₂ h2 hne
    have hlt := hρ1_sep (w₁, w₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hne⟩)
    linarith
  have hρ_rad : ∀ C ∈ 𝒞, ρ < C.radius := fun C hC => lt_trans (lt_trans hρ_lt3 hρ3_lt) (hρ2_rad C hC)
  have hδ_props : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      let C := circ e he
      let δ := trimDelta C ρ
      let a := (angsOf e he)[r]'(by omega)
      let b := (angsOf e he)[r + 1]'hr
      0 < δ ∧ δ < Real.pi / 6 ∧ 4 * δ < b - a ∧ 4 * δ < 2 * Real.pi - (b - a) ∧
      4 * C.radius ^ 2 * Real.sin (δ / 2) ^ 2 = ρ ^ 2 := by
    intro e he r hr
    dsimp only
    set σ : Σ e' : {e' : Sym2 Q // e' ∈ G.edgeFinset}, Fin ((angsOf e'.1 e'.2).length - 1) :=
      ⟨⟨e, he⟩, ⟨r, Nat.lt_sub_of_add_lt hr⟩⟩
    obtain ⟨ha, hab, hb⟩ := hang_bounds e he r hr
    have hspan := hθ_span e he
    have hB : 0 < min (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega)) / 4)
                      ((2 * Real.pi - ((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega))) / 4) :=
      lt_min (by linarith) (by linarith)
    have hρ_bound := lt_trans hρ_lt3 (hρ3_trim σ (Finset.mem_univ σ))
    have hδ_lt := trimDelta_lt_of_bound (circ e he) hρ_pos hB hρ_bound
    have htp := trimDelta_props (circ e he) hρ_pos (hρ_rad (circ e he) (hcirc_mem e he))
    have hsq : 4 * (circ e he).radius ^ 2 * Real.sin (trimDelta (circ e he) ρ / 2) ^ 2 = ρ ^ 2 := by
      rw [htp.2.2.1]; field_simp [ne_of_gt (circ e he).radius_pos]; ring
    exact ⟨htp.1, lt_of_lt_of_le hδ_lt (min_le_left _ _),
      by linarith [lt_of_lt_of_le hδ_lt (min_le_right _ _), min_le_left (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega)) / 4) ((2 * Real.pi - ((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega))) / 4)],
      by linarith [lt_of_lt_of_le hδ_lt (min_le_right _ _), min_le_right (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega)) / 4) ((2 * Real.pi - ((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega))) / 4)],
      hsq⟩
  have hnonEnd_far : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length)
      (w : P2), w ∈ S_pts →
      w ≠ (circ e he).pt ((angsOf e he)[r]'(by omega)) →
      w ≠ (circ e he).pt ((angsOf e he)[r + 1]'hr) →
      ∀ p ∈ closedArc (circ e he) ((angsOf e he)[r]'(by omega)) ((angsOf e he)[r + 1]'hr),
      3 * ρ < Real.sqrt (distSq2 p w) := by
    intro e he r hr w hw hne1 hne2 p hp
    set σ : Σ e' : {e' : Sym2 Q // e' ∈ G.edgeFinset}, Fin ((angsOf e'.1 e'.2).length - 1) :=
      ⟨⟨e, he⟩, ⟨r, Nat.lt_sub_of_add_lt hr⟩⟩
    have hmem : (σ, w) ∈ nonEndPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ σ, hw⟩, hne1, hne2⟩
    have hlt := hρ_nonEnd ⟨(σ, w), hmem⟩ (Finset.mem_attach _ _)
    have hd_le := (hnonEnd_dist (σ, w) hmem).choose_spec.2 p hp
    have hsqrt_le : Real.sqrt (hnonEnd_dist (σ, w) hmem).choose ≤ Real.sqrt (distSq2 p w) :=
      Real.sqrt_le_sqrt hd_le
    linarith
  -- Step 4: Positive distance `η > 0` between any two distinct trimmed closed arcs!
  let subPairFinset := (subArcFinset ×ˢ subArcFinset).filter (fun s => s.1 ≠ s.2)
  have htrim_disj : ∀ s ∈ subPairFinset,
      let C₁ := circ s.1.1.1 s.1.1.2
      let C₂ := circ s.2.1.1 s.2.1.2
      let a₁ := (angsOf s.1.1.1 s.1.1.2)[s.1.2.1]'(by have := s.1.2.2; omega)
      let b₁ := (angsOf s.1.1.1 s.1.1.2)[s.1.2.1 + 1]'(by have := s.1.2.2; omega)
      let a₂ := (angsOf s.2.1.1 s.2.1.2)[s.2.2.1]'(by have := s.2.2.2; omega)
      let b₂ := (angsOf s.2.1.1 s.2.1.2)[s.2.2.1 + 1]'(by have := s.2.2.2; omega)
      Disjoint (closedArc C₁ (a₁ + trimDelta C₁ ρ) (b₁ - trimDelta C₁ ρ))
               (closedArc C₂ (a₂ + trimDelta C₂ ρ) (b₂ - trimDelta C₂ ρ)) := by
    intro s hs
    have hne : s.1 ≠ s.2 := (Finset.mem_filter.mp hs).2
    have hor : s.1.1.1 ≠ s.2.1.1 ∨ s.1.2.1 ≠ s.2.2.1 := by
      by_contra h; push Not at h
      apply hne
      rcases s with ⟨⟨⟨e₁, h1⟩, ⟨r₁, hr1⟩⟩, ⟨⟨e₂, h2⟩, ⟨r₂, hr2⟩⟩⟩
      dsimp only at h
      rcases h with ⟨he_eq, hr_eq⟩; subst he_eq; subst hr_eq; rfl
    have hdisj := hsub_disj s.1.1.1 s.1.1.2 s.1.2.1 (by have := s.1.2.2; omega)
      s.2.1.1 s.2.1.2 s.2.2.1 (by have := s.2.2.2; omega) hor
    have hd1 := (hδ_props s.1.1.1 s.1.1.2 s.1.2.1 (by have := s.1.2.2; omega)).1
    have hd2 := (hδ_props s.2.1.1 s.2.1.2 s.2.2.1 (by have := s.2.2.2; omega)).1
    rw [Set.disjoint_left]
    rintro p ⟨t₁, h1a, h1b, hp1⟩ ⟨t₂, h2a, h2b, hp2⟩
    exact Set.disjoint_left.mp hdisj ⟨t₁, by linarith, by linarith, hp1⟩ ⟨t₂, by linarith, by linarith, hp2⟩
  have htrim_dist : ∀ s ∈ subPairFinset, ∃ d : ℝ, 0 < d ∧
      ∀ p ∈ closedArc (circ s.1.1.1 s.1.1.2)
        (((angsOf s.1.1.1 s.1.1.2)[s.1.2.1]'(by have := s.1.2.2; omega)) + trimDelta (circ s.1.1.1 s.1.1.2) ρ)
        (((angsOf s.1.1.1 s.1.1.2)[s.1.2.1 + 1]'(by have := s.1.2.2; omega)) - trimDelta (circ s.1.1.1 s.1.1.2) ρ),
      ∀ q ∈ closedArc (circ s.2.1.1 s.2.1.2)
        (((angsOf s.2.1.1 s.2.1.2)[s.2.2.1]'(by have := s.2.2.2; omega)) + trimDelta (circ s.2.1.1 s.2.1.2) ρ)
        (((angsOf s.2.1.1 s.2.1.2)[s.2.2.1 + 1]'(by have := s.2.2.2; omega)) - trimDelta (circ s.2.1.1 s.2.1.2) ρ),
      d ≤ distSq2 p q := by
    intro s hs
    have hp1 := hδ_props s.1.1.1 s.1.1.2 s.1.2.1 (by have := s.1.2.2; omega)
    have hp2 := hδ_props s.2.1.1 s.2.1.2 s.2.2.1 (by have := s.2.2.2; omega)
    exact closedArc_disjoint_distSq_pos _ _ (by linarith [hp1.1, hp1.2.2.1])
      (by linarith [hp2.1, hp2.2.2.1]) (htrim_disj s hs)
  obtain ⟨η, hη_pos, _, hη_bound⟩ := exists_pos_lt_finset subPairFinset.attach
    (fun s => Real.sqrt (htrim_dist s.1 s.2).choose)
    (fun s _ => Real.sqrt_pos.mpr (htrim_dist s.1 s.2).choose_spec.1) ρ hρ_pos
  -- Step 5: Choose a single uniform subdivision count `N ≥ 2` such that for EVERY sub-arc `σ`:
  -- `h = (b - a - 2δ) / N` satisfies `h < π / 3`, `h < 2 (sin(3δ/2) - sin(δ/2))`, and `R * h < min (η / 3) ρ`!
  obtain ⟨stepMax, hstep_pos, hstep_lt, hstep_bound⟩ := exists_pos_lt_finset subArcFinset
    (fun σ =>
      let C := circ σ.1.1 σ.1.2
      let δ := trimDelta C ρ
      min (2 * (Real.sin (3 * δ / 2) - Real.sin (δ / 2))) (min (η / 3) ρ / C.radius))
    (fun σ _ => by
      dsimp only
      have hp := hδ_props σ.1.1 σ.1.2 σ.2.1 (by have := σ.2.2; omega)
      have hsin_lt : Real.sin (trimDelta (circ σ.1.1 σ.1.2) ρ / 2) <
          Real.sin (3 * trimDelta (circ σ.1.1 σ.1.2) ρ / 2) :=
        Real.strictMonoOn_sin ⟨by linarith [hp.1, Real.pi_pos], by linarith [hp.2.1, Real.pi_pos]⟩
          ⟨by linarith [hp.1, Real.pi_pos], by linarith [hp.2.1, Real.pi_pos]⟩ (by linarith [hp.1])
      exact lt_min (by linarith) (div_pos (lt_min (by linarith) hρ_pos) (circ σ.1.1 σ.1.2).radius_pos))
    (Real.pi / 3) (by positivity)
  obtain ⟨N, hN2, hN_gt⟩ : ∃ N : ℕ, 2 ≤ N ∧ 2 * Real.pi / stepMax < (N : ℝ) := by
    refine ⟨max 2 (Nat.ceil (2 * Real.pi / stepMax) + 1), le_max_left _ _, ?_⟩
    calc 2 * Real.pi / stepMax
        < (Nat.ceil (2 * Real.pi / stepMax) : ℝ) + 1 := by linarith [Nat.le_ceil (2 * Real.pi / stepMax)]
      _ = ((Nat.ceil (2 * Real.pi / stepMax) + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((max 2 (Nat.ceil (2 * Real.pi / stepMax) + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hh_props : ∀ e (he : e ∈ G.edgeFinset) (r : ℕ) (hr : r + 1 < (angsOf e he).length),
      let C := circ e he
      let δ := trimDelta C ρ
      let a := (angsOf e he)[r]'(by omega)
      let b := (angsOf e he)[r + 1]'hr
      let h := (b - a - 2 * δ) / (N : ℝ)
      0 < h ∧ h < Real.pi / 3 ∧ h < 2 * (Real.sin (3 * δ / 2) - Real.sin (δ / 2)) ∧
      C.radius * h < η / 3 ∧ C.radius * h < ρ := by
    intro e he r hr
    dsimp only
    set σ : Σ e' : {e' : Sym2 Q // e' ∈ G.edgeFinset}, Fin ((angsOf e'.1 e'.2).length - 1) :=
      ⟨⟨e, he⟩, ⟨r, Nat.lt_sub_of_add_lt hr⟩⟩
    have hp := hδ_props e he r hr
    have hnum_pos : 0 < (angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ := by
      linarith [hp.1, hp.2.2.1]
    have hnum_lt : (angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ < 2 * Real.pi := by
      obtain ⟨ha, _, hb⟩ := hang_bounds e he r hr
      linarith [hθ_span e he, hp.1]
    have hh_lt_step : ((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) - 2 * trimDelta (circ e he) ρ) / (N : ℝ) <
        stepMax := by
      rw [div_lt_iff₀ hN_pos]
      have hmul : 2 * Real.pi < (N : ℝ) * stepMax := by
        rwa [div_lt_iff₀ hstep_pos] at hN_gt
      linarith
    have hsb := hstep_bound σ (Finset.mem_univ σ)
    have hsb1 : stepMax < 2 * (Real.sin (3 * trimDelta (circ e he) ρ / 2) - Real.sin (trimDelta (circ e he) ρ / 2)) :=
      lt_of_lt_of_le hsb (min_le_left _ _)
    have hsb2 : stepMax < min (η / 3) ρ / (circ e he).radius :=
      lt_of_lt_of_le hsb (min_le_right _ _)
    have hRh : (circ e he).radius * (((angsOf e he)[r + 1]'hr - (angsOf e he)[r]'(by omega) -
        2 * trimDelta (circ e he) ρ) / (N : ℝ)) < min (η / 3) ρ := by
      have h1 : (circ e he).radius * stepMax < min (η / 3) ρ := by
        rwa [lt_div_iff₀ (circ e he).radius_pos, mul_comm] at hsb2
      have h2 := mul_lt_mul_of_pos_left hh_lt_step (circ e he).radius_pos
      linarith
    exact ⟨div_pos hnum_pos hN_pos, lt_trans hh_lt_step hstep_lt, lt_trans hh_lt_step hsb1,
      lt_of_lt_of_le hRh (min_le_left _ _), lt_of_lt_of_le hRh (min_le_right _ _)⟩
  -- Step 6: Around each `w ∈ I_pts`, pick general-position inner chord points on `∂B(w, ρ/2)`!
  -- Edges passing through `w ∈ I_pts`:
  let edgeAt (w : P2) : Finset {e : Sym2 Q // e ∈ G.edgeFinset} :=
    G.edgeFinset.attach.filter (fun e => w ∈ openArc (circ e.1 e.2) (θ1 e.1 e.2) (θ2 e.1 e.2))
  -- For each `e ∈ edgeAt w`, there is a unique interior split index `r` (`0 < r`, `r + 1 < len`) with `C.pt angs[r] = w`!
  have hedgeAt_idx : ∀ w ∈ I_pts, ∀ e ∈ edgeAt w,
      ∃ r, 0 < r ∧ ∃ hr : r + 1 < (angsOf e.1 e.2).length,
        (circ e.1 e.2).pt ((angsOf e.1 e.2)[r]'(by omega)) = w := by
    intro w hw e he
    exact splitAngles_mem_of_I I_pts (circ e.1 e.2) (hθ_span e.1 e.2) hw (Finset.mem_filter.mp he).2
  let idxAt (w : P2) (e : {e : Sym2 Q // e ∈ G.edgeFinset}) : ℕ :=
    if h : w ∈ I_pts ∧ e ∈ edgeAt w then (hedgeAt_idx w h.1 e h.2).choose else 0
  have hidxAt_spec : ∀ w (hw : w ∈ I_pts) (e : {e : Sym2 Q // e ∈ G.edgeFinset}) (he : e ∈ edgeAt w),
      0 < idxAt w e ∧ ∃ hr : idxAt w e + 1 < (angsOf e.1 e.2).length,
        (circ e.1 e.2).pt ((angsOf e.1 e.2)[idxAt w e]'(by omega)) = w := by
    intro w hw e he
    have hcond : w ∈ I_pts ∧ e ∈ edgeAt w := ⟨hw, he⟩
    simp only [idxAt, dite_eq_left_of_eq_true (eq_true hcond)]
    exact (hedgeAt_idx w hw e he).choose_spec
  have hidxAt_uniq : ∀ w (hw : w ∈ I_pts) (e : {e : Sym2 Q // e ∈ G.edgeFinset})
      (r : ℕ) (hr1 : 0 < r) (hr2 : r + 1 < (angsOf e.1 e.2).length),
      (circ e.1 e.2).pt ((angsOf e.1 e.2)[r]'(by omega)) = w →
      e ∈ edgeAt w ∧ idxAt w e = r := by
    intro w hw e r hr1 hr2 hpt
    have hmem : e ∈ edgeAt w := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
      have hm := splitAngles_mem_mid I_pts (circ e.1 e.2) hr1 hr2
      rw [← hpt]; exact hm.2.2.2
    refine ⟨hmem, ?_⟩
    obtain ⟨h1, h2, hpt'⟩ := hidxAt_spec w hw e hmem
    by_contra hne
    have hm1 := splitAngles_mem_mid I_pts (circ e.1 e.2) h1 h2
    have hm2 := splitAngles_mem_mid I_pts (circ e.1 e.2) hr1 hr2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' := splitAngles_mono I_pts (circ e.1 e.2) (hθ_lt e.1 e.2) (Nat.lt_of_succ_lt h2) (Nat.lt_of_succ_lt hr2) hlt
      exact (circ e.1 e.2).pt_ne_of_lt_two_pi hlt' (by linarith [hθ_span e.1 e.2, hm1.1, hm2.2.1]) (hpt'.trans hpt.symm)
    · have hgt' := splitAngles_mono I_pts (circ e.1 e.2) (hθ_lt e.1 e.2) (Nat.lt_of_succ_lt hr2) (Nat.lt_of_succ_lt h2) hgt
      exact (circ e.1 e.2).pt_ne_of_lt_two_pi hgt' (by linarith [hθ_span e.1 e.2, hm2.1, hm1.2.1]) (hpt.trans hpt'.symm)
  -- For each `w ∈ I_pts`, the outer entry/exit points on `∂B(w, ρ)` of edges in `edgeAt w` are pairwise distinct!
  let outerIn (w : P2) (e : {e : Sym2 Q // e ∈ G.edgeFinset}) : P2 :=
    (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 - trimDelta (circ e.1 e.2) ρ)
  let outerOut (w : P2) (e : {e : Sym2 Q // e ∈ G.edgeFinset}) : P2 :=
    (circ e.1 e.2).pt ((angsOf e.1 e.2).getD (idxAt w e) 0 + trimDelta (circ e.1 e.2) ρ)
  have houter_on_ball : ∀ w (hw : w ∈ I_pts) (e : {e : Sym2 Q // e ∈ G.edgeFinset}) (he : e ∈ edgeAt w),
      distSq2 (outerIn w e) w = ρ ^ 2 ∧ distSq2 (outerOut w e) w = ρ ^ 2 ∧
      outerIn w e ∈ openArc (circ e.1 e.2) ((angsOf e.1 e.2)[idxAt w e - 1]'(by have := (hidxAt_spec w hw e he).2.choose; omega))
        ((angsOf e.1 e.2)[idxAt w e]'(by have := (hidxAt_spec w hw e he).2.choose; omega)) ∧
      outerOut w e ∈ openArc (circ e.1 e.2) ((angsOf e.1 e.2)[idxAt w e]'(by have := (hidxAt_spec w hw e he).2.choose; omega))
        ((angsOf e.1 e.2)[idxAt w e + 1]'((hidxAt_spec w hw e he).2.choose)) := by
    intro w hw e he
    obtain ⟨h1, h2, hpt⟩ := hidxAt_spec w hw e he
    have htp := trimDelta_props (circ e.1 e.2) hρ_pos (hρ_rad _ (hcirc_mem e.1 e.2))
    have hget : (angsOf e.1 e.2).getD (idxAt w e) 0 = (angsOf e.1 e.2)[idxAt w e]'(by omega) :=
      hang_getD e.1 e.2 (idxAt w e) (by omega)
    have hdp_prev := hδ_props e.1 e.2 (idxAt w e - 1) (by omega)
    have hdp_next := hδ_props e.1 e.2 (idxAt w e) h2
    have hidx_sub : idxAt w e - 1 + 1 = idxAt w e := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [outerIn]; rw [hget]
      have h := htp.2.2.2.2 ((angsOf e.1 e.2)[idxAt w e]'(by omega)); rwa [hpt] at h
    · dsimp only [outerOut]; rw [hget]
      have h := htp.2.2.2.1 ((angsOf e.1 e.2)[idxAt w e]'(by omega)); rwa [hpt] at h
    · dsimp only [outerIn]; rw [hget]
      refine ⟨(angsOf e.1 e.2)[idxAt w e]'(by omega) - trimDelta (circ e.1 e.2) ρ, ?_, by linarith [hdp_prev.1], rfl⟩
      have h4 := hdp_prev.2.2.1
      have h5 : (angsOf e.1 e.2)[idxAt w e - 1 + 1]'(by omega) = (angsOf e.1 e.2)[idxAt w e]'(by omega) := by congr 1
      rw [h5] at h4; linarith [hdp_prev.1]
    · dsimp only [outerOut]; rw [hget]
      exact ⟨(angsOf e.1 e.2)[idxAt w e]'(by omega) + trimDelta (circ e.1 e.2) ρ,
        by linarith [hdp_next.1], by linarith [hdp_next.1, hdp_next.2.2.1], rfl⟩
  -- Construct general-position inner chords at each `w ∈ I_pts`!
  have hinner_exists : ∀ w (hw : w ∈ I_pts),
      ∃ (ε : ℝ) (φin φout β' : {e : Sym2 Q // e ∈ G.edgeFinset} → ℝ),
        0 < ε ∧ ε ≤ Real.pi / 6 ∧
        (∀ e ∈ edgeAt w, annPt w ρ (φin e) = outerIn w e ∧ annPt w ρ (φout e) = outerOut w e ∧
          |β' e - φout e| < ε) ∧
        (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, e₁ ≠ e₂ →
          Real.cos (φin e₁ - φin e₂) ≤ Real.cos (2 * ε) ∧
          Real.cos (φout e₁ - φout e₂) ≤ Real.cos (2 * ε)) ∧
        (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w,
          Real.cos (φin e₁ - φout e₂) ≤ Real.cos (2 * ε)) ∧
        (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, ∀ e₃ ∈ edgeAt w, ∀ p : P2,
          p ∈ openSeg (annPt w (ρ / 2) (φin e₁)) (annPt w (ρ / 2) (β' e₁)) →
          p ∈ openSeg (annPt w (ρ / 2) (φin e₂)) (annPt w (ρ / 2) (β' e₂)) →
          p ∈ openSeg (annPt w (ρ / 2) (φin e₃)) (annPt w (ρ / 2) (β' e₃)) →
          e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃) := by
    intro w hw
    let Sw : Finset P2 := (edgeAt w).image (outerIn w) ∪ (edgeAt w).image (outerOut w)
    have hSw : ∀ p ∈ Sw, distSq2 p w = ρ ^ 2 := by
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩; exact (houter_on_ball w hw e he).1
      · rcases Finset.mem_image.mp h with ⟨e, he, rfl⟩; exact (houter_on_ball w hw e he).2.1
    obtain ⟨φ, ε, hε0, hε_le, hφ_pt, hφ_sep⟩ := exists_angle_sep_on_circle w hρ_pos Sw hSw
    have hne_in : ∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, e₁ ≠ e₂ → outerIn w e₁ ≠ outerIn w e₂ := by
      intro e₁ h1 e₂ h2 hne heq
      have hdisj := hsub_disj e₁.1 e₁.2 (idxAt w e₁ - 1) (by have := (hidxAt_spec w hw e₁ h1).2.choose; omega)
        e₂.1 e₂.2 (idxAt w e₂ - 1) (by have := (hidxAt_spec w hw e₂ h2).2.choose; omega)
        (Or.inl (fun h => hne (Subtype.ext h)))
      have ho1 := (houter_on_ball w hw e₁ h1).2.2.1
      have ho2 := (houter_on_ball w hw e₂ h2).2.2.1
      have hsub1 : idxAt w e₁ - 1 + 1 = idxAt w e₁ := by have := (hidxAt_spec w hw e₁ h1).1; omega
      have hsub2 : idxAt w e₂ - 1 + 1 = idxAt w e₂ := by have := (hidxAt_spec w hw e₂ h2).1; omega
      simp only [hsub1, hsub2] at hdisj
      exact Set.disjoint_left.mp hdisj ho1 (heq ▸ ho2)
    have hne_out : ∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, e₁ ≠ e₂ → outerOut w e₁ ≠ outerOut w e₂ := by
      intro e₁ h1 e₂ h2 hne heq
      have hdisj := hsub_disj e₁.1 e₁.2 (idxAt w e₁) (hidxAt_spec w hw e₁ h1).2.choose
        e₂.1 e₂.2 (idxAt w e₂) (hidxAt_spec w hw e₂ h2).2.choose
        (Or.inl (fun h => hne (Subtype.ext h)))
      exact Set.disjoint_left.mp hdisj (houter_on_ball w hw e₁ h1).2.2.2
        (heq ▸ (houter_on_ball w hw e₂ h2).2.2.2)
    have hne_io : ∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, outerIn w e₁ ≠ outerOut w e₂ := by
      intro e₁ h1 e₂ h2 heq
      have hor : e₁.1 ≠ e₂.1 ∨ idxAt w e₁ - 1 ≠ idxAt w e₂ := by
        by_cases h : e₁ = e₂
        · subst h; right; have := (hidxAt_spec w hw e₁ h1).1; omega
        · left; exact fun heq' => h (Subtype.ext heq')
      have hdisj := hsub_disj e₁.1 e₁.2 (idxAt w e₁ - 1) (by have := (hidxAt_spec w hw e₁ h1).2.choose; omega)
        e₂.1 e₂.2 (idxAt w e₂) (hidxAt_spec w hw e₂ h2).2.choose hor
      have hsub1 : idxAt w e₁ - 1 + 1 = idxAt w e₁ := by have := (hidxAt_spec w hw e₁ h1).1; omega
      simp only [hsub1] at hdisj
      exact Set.disjoint_left.mp hdisj (houter_on_ball w hw e₁ h1).2.2.1
        (heq ▸ (houter_on_ball w hw e₂ h2).2.2.2)
    let eqv := (edgeAt w).equivFin
    let Γw : Circle2 := ⟨w, ρ / 2, by linarith⟩
    obtain ⟨β_fin, hβ_near, _, _, _, hno3_fin⟩ := exists_general_pos_chords Γw (edgeAt w).card
      (fun i => φ (outerIn w (eqv.symm i).1))
      (fun i => φ (outerOut w (eqv.symm i).1))
      ε hε0 (by linarith [Real.pi_pos])
      (fun i j hij => hφ_sep _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (eqv.symm i).2))
        _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (eqv.symm j).2))
        (hne_in _ (eqv.symm i).2 _ (eqv.symm j).2 (fun h => hij (eqv.symm.injective (Subtype.ext h)))))
      (fun i j hij => hφ_sep _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (eqv.symm i).2))
        _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (eqv.symm j).2))
        (hne_out _ (eqv.symm i).2 _ (eqv.symm j).2 (fun h => hij (eqv.symm.injective (Subtype.ext h)))))
      (fun i j => hφ_sep _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (eqv.symm i).2))
        _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (eqv.symm j).2))
        (hne_io _ (eqv.symm i).2 _ (eqv.symm j).2))
    let β' : {e : Sym2 Q // e ∈ G.edgeFinset} → ℝ := fun e =>
      if h : e ∈ edgeAt w then β_fin (eqv ⟨e, h⟩) else 0
    refine ⟨ε, fun e => φ (outerIn w e), fun e => φ (outerOut w e), β', hε0, hε_le, ?_, ?_, ?_, ?_⟩
    · intro e he
      refine ⟨hφ_pt _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
        hφ_pt _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)), ?_⟩
      dsimp [β']; rw [dite_eq_left_of_eq_true (eq_true he)]
      simpa using hβ_near (eqv ⟨e, he⟩)
    · intro e₁ h1 e₂ h2 hne
      exact ⟨hφ_sep _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h1))
          _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h2)) (hne_in e₁ h1 e₂ h2 hne),
        hφ_sep _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1))
          _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h2)) (hne_out e₁ h1 e₂ h2 hne)⟩
    · intro e₁ h1 e₂ h2
      exact hφ_sep _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h1))
        _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h2)) (hne_io e₁ h1 e₂ h2)
    · intro e₁ h1 e₂ h2 e₃ h3 p hp1 hp2 hp3
      dsimp [β'] at hp1 hp2 hp3
      rw [dite_eq_left_of_eq_true (eq_true h1)] at hp1
      rw [dite_eq_left_of_eq_true (eq_true h2)] at hp2
      rw [dite_eq_left_of_eq_true (eq_true h3)] at hp3
      have h1' : p ∈ openSeg (Γw.pt (φ (outerIn w (eqv.symm (eqv ⟨e₁, h1⟩)).1)))
          (Γw.pt (β_fin (eqv ⟨e₁, h1⟩))) := by simpa [Γw, Circle2.pt, annPt] using hp1
      have h2' : p ∈ openSeg (Γw.pt (φ (outerIn w (eqv.symm (eqv ⟨e₂, h2⟩)).1)))
          (Γw.pt (β_fin (eqv ⟨e₂, h2⟩))) := by simpa [Γw, Circle2.pt, annPt] using hp2
      have h3' : p ∈ openSeg (Γw.pt (φ (outerIn w (eqv.symm (eqv ⟨e₃, h3⟩)).1)))
          (Γw.pt (β_fin (eqv ⟨e₃, h3⟩))) := by simpa [Γw, Circle2.pt, annPt] using hp3
      rcases hno3_fin (eqv ⟨e₁, h1⟩) (eqv ⟨e₂, h2⟩) (eqv ⟨e₃, h3⟩) p h1' h2' h3' with h | h | h
      · exact Or.inl (congrArg Subtype.val (eqv.injective h))
      · exact Or.inr (Or.inl (congrArg Subtype.val (eqv.injective h)))
      · exact Or.inr (Or.inr (congrArg Subtype.val (eqv.injective h)))
  -- Extract canonical functions `ε_w`, `φin_w`, `φout_w`, `β'_w` for each `w ∈ I_pts`!
  let εOf (w : P2) : ℝ := if hw : w ∈ I_pts then (hinner_exists w hw).choose else 1
  let φinOf (w : P2) : {e : Sym2 Q // e ∈ G.edgeFinset} → ℝ :=
    if hw : w ∈ I_pts then (hinner_exists w hw).choose_spec.choose else fun _ => 0
  let φoutOf (w : P2) : {e : Sym2 Q // e ∈ G.edgeFinset} → ℝ :=
    if hw : w ∈ I_pts then (hinner_exists w hw).choose_spec.choose_spec.choose else fun _ => 0
  let β'Of (w : P2) : {e : Sym2 Q // e ∈ G.edgeFinset} → ℝ :=
    if hw : w ∈ I_pts then (hinner_exists w hw).choose_spec.choose_spec.choose_spec.choose else fun _ => 0
  have hinner_spec : ∀ w (hw : w ∈ I_pts),
      0 < εOf w ∧ εOf w ≤ Real.pi / 6 ∧
      (∀ e ∈ edgeAt w, annPt w ρ (φinOf w e) = outerIn w e ∧ annPt w ρ (φoutOf w e) = outerOut w e ∧
        |β'Of w e - φoutOf w e| < εOf w) ∧
      (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, e₁ ≠ e₂ →
        Real.cos (φinOf w e₁ - φinOf w e₂) ≤ Real.cos (2 * εOf w) ∧
        Real.cos (φoutOf w e₁ - φoutOf w e₂) ≤ Real.cos (2 * εOf w)) ∧
      (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w,
        Real.cos (φinOf w e₁ - φoutOf w e₂) ≤ Real.cos (2 * εOf w)) ∧
      (∀ e₁ ∈ edgeAt w, ∀ e₂ ∈ edgeAt w, ∀ e₃ ∈ edgeAt w, ∀ p : P2,
        p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₁)) (annPt w (ρ / 2) (β'Of w e₁)) →
        p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₂)) (annPt w (ρ / 2) (β'Of w e₂)) →
        p ∈ openSeg (annPt w (ρ / 2) (φinOf w e₃)) (annPt w (ρ / 2) (β'Of w e₃)) →
        e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃) := by
    intro w hw
    simp only [εOf, φinOf, φoutOf, β'Of, dite_eq_left_of_eq_true (eq_true hw)]
    exact (hinner_exists w hw).choose_spec.choose_spec.choose_spec.choose_spec
  -- Step 7: Define the polygonal chains `chains e he` using `arcChain`!
  let pinFn (e : Sym2 Q) (he : e ∈ G.edgeFinset) (r : ℕ) : P2 :=
    let w := (circ e he).pt ((angsOf e he).getD r 0)
    annPt w (ρ / 2) (φinOf w ⟨e, he⟩)
  let poutFn (e : Sym2 Q) (he : e ∈ G.edgeFinset) (r : ℕ) : P2 :=
    let w := (circ e he).pt ((angsOf e he).getD r 0)
    annPt w (ρ / 2) (β'Of w ⟨e, he⟩)
  let chains : ∀ e ∈ G.edgeFinset, List P2 := fun e he =>
    arcChain (circ e he) (angsOf e he) (trimDelta (circ e he) ρ) N (pinFn e he) (poutFn e he)
  have htrim_far : ∀ e₁ (h1 : e₁ ∈ G.edgeFinset) (r₁ : ℕ) (hr1 : r₁ + 1 < (angsOf e₁ h1).length)
      e₂ (h2 : e₂ ∈ G.edgeFinset) (r₂ : ℕ) (hr2 : r₂ + 1 < (angsOf e₂ h2).length),
      (e₁ ≠ e₂ ∨ r₁ ≠ r₂) →
      ∀ p ∈ closedArc (circ e₁ h1) (((angsOf e₁ h1)[r₁]'(Nat.lt_of_succ_lt hr1)) + trimDelta (circ e₁ h1) ρ)
                                   (((angsOf e₁ h1)[r₁ + 1]'hr1) - trimDelta (circ e₁ h1) ρ),
      ∀ q ∈ closedArc (circ e₂ h2) (((angsOf e₂ h2)[r₂]'(Nat.lt_of_succ_lt hr2)) + trimDelta (circ e₂ h2) ρ)
                                   (((angsOf e₂ h2)[r₂ + 1]'hr2) - trimDelta (circ e₂ h2) ρ),
      η < Real.sqrt (distSq2 p q) := by
    intro e₁ h1 r₁ hr1 e₂ h2 r₂ hr2 hne p hp q hq
    set σ₁ : Σ e'' : {e'' : Sym2 Q // e'' ∈ G.edgeFinset}, Fin ((angsOf e''.1 e''.2).length - 1) :=
      ⟨⟨e₁, h1⟩, ⟨r₁, Nat.lt_sub_of_add_lt hr1⟩⟩
    set σ₂ : Σ e'' : {e'' : Sym2 Q // e'' ∈ G.edgeFinset}, Fin ((angsOf e''.1 e''.2).length - 1) :=
      ⟨⟨e₂, h2⟩, ⟨r₂, Nat.lt_sub_of_add_lt hr2⟩⟩
    have hne_σ : σ₁ ≠ σ₂ := fun h => by
      rcases hne with hne' | hne'
      · exact hne' (congrArg (fun s => s.1.1) h)
      · exact hne' (congrArg (fun s => s.2.1) h)
    have hs_mem : (σ₁, σ₂) ∈ subPairFinset :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne_σ⟩
    have hd_ge := (htrim_dist (σ₁, σ₂) hs_mem).choose_spec.2 p hp q hq
    have hη_lt := hη_bound ⟨(σ₁, σ₂), hs_mem⟩ (Finset.mem_attach _ _)
    exact lt_of_lt_of_le hη_lt (Real.sqrt_le_sqrt hd_ge)
  let d : CircData Q G 𝒞 circ θ1 θ2 :=
    ⟨I_pts, hI_notQ, ρ, η, N, hρ_pos, hη_pos, hN2, edgeAt,
     fun w _ e he => (Finset.mem_filter.mp he).2,
     idxAt, εOf, φinOf, φoutOf, β'Of, hsub_no_S, hsub_disj, hsub_end_mem_S, hρ_sep, hρ_rad,
     hδ_props, hnonEnd_far, htrim_far, hh_props, hidxAt_spec, hidxAt_uniq, hinner_spec⟩
  exact circ_finish hcirc_mem hθ_lt hθ_span hends d hdisj_same

end JSP000528
