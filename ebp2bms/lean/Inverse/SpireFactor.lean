import Inverse.SpirePath

/-! # Identifying the copied span under the first index-one node -/
namespace Ytosk.Inverse.Spire
open T Forest Graft Levels
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
variable {d e k r q : Nat} {M L A B C N P : Mat} {x y u b : T} {F G H : T → T}

theorem span_one (h : Span r k C e H) (hw : Word e M x) :
    ∃ L u, Word (k+1) L u ∧ C ++ M = (k,r+1,0)::L ∧ H x = node r u := by
  induction h generalizing M x with
  | start hf => exact ⟨_,_,hf.join hw,rfl,rfl⟩
  | step _ _ hf ih =>
    rw [List.append_assoc,List.cons_append];exact ih ((hf.join hw).single _)

theorem iterate_one (h : Span 0 d C e H) (n : Nat) :
    Single d (copies C (e-d) (n+1)) (H^[n+1] z) := by
  have hw := (h.iterate n).lift (e-d)
  rw [Nat.add_sub_of_le h.head.2.2.le] at hw
  have hc : copies C (e-d) (n+1) = C ++ liftBy (e-d) (copies C (e-d) n) := by
    rw [copies,copies,Nat.add_comm n 1,List.range_add,List.flatMap_append,List.flatMap_map]
    simp [lift_shift,TRIO.shiftr01,List.map_flatMap,Function.comp_def,Nat.add_mul,
      Nat.add_left_comm,Nat.add_comm]
  obtain ⟨_,_,hv,ha,he⟩ := span_one h hw
  rw [hc,Function.iterate_succ_apply',ha,he]
  exact .mk hv

theorem at_parent (h : Badge.Located A d) (hs : SInvX N) (hw : Full (d+1) L u)
    (he : N.take (A ++ (d,r+1,0)::L).length = A ++ (d,r+1,0)::L)
    (hd : entry N 0 (A ++ (d,r+1,0)::L).length = d+1) :
    col N A.length = (d,r+1,0) ∧ par N 0 (A ++ (d,r+1,0)::L).length = some A.length := by
  have hc : col N A.length = (d,r+1,0) := by
    rw [← col_take _ (by simp : A.length < (A ++ (d,r+1,0)::L).length),he]
    exact Blocks.col_right _ ((d,r+1,0)::L) 0
  refine ⟨hc,?_⟩
  obtain ⟨p,hp⟩ := h hs (front he)
  have ht := congrArg List.length he
  simp only [List.length_take,List.length_append,List.length_cons] at ht
  have hx : Seat N A.length (d+1) (A ++ [(d,r+1,0)]).length := by
    simpa using hp.child hs (by omega) hc
  rw [← List.singleton_append,← List.append_assoc] at he hd ⊢
  exact (hx.append hw.word he).parent hd

theorem Path.factor (h : Path d A e F) (hloc : Badge.Located B d) (hs : SInvX N)
    (he : N.take (B++A).length = B++A) (hd : entry N 0 (B++A).length = e)
    (hq : Anc0 N q (B++A).length) (hl : q < (B++A).length) (hr : entry N 1 q = r+1)
    (hb : ∀ j, Anc0 N j (B++A).length → q < j → j < (B++A).length → r+1 < entry N 1 j) :
    ∃ L C k G H, A = L ++ C ∧ q = (B ++ L).length ∧
      (Path d L k G ∨ (L = [] ∧ k = d ∧ G = id ∧ r = 0)) ∧ Span r k C e H ∧ F = G ∘ H := by
  have path {i p : Nat} (ht : Anc0 N q i) (hl : q < i) (hp : par N 0 i = some p) :
      Anc0 N q p := by
    cases ht with
    | refl => omega
    | step hh hv => rw [hp] at hh; cases hh; exact hv
  induction h with
  | start hw =>
    obtain ⟨hc,hp⟩ := at_parent hloc hs hw he hd
    have ht := path hq hl hp
    rcases ht.le.eq_or_lt with hq'|hq'
    · rw [hq',e1_of_col hc] at hr
      cases Nat.succ.inj hr.symm
      exact ⟨[],_,_,id,_,rfl,by simpa using hq',.inr ⟨rfl,rfl,rfl,rfl⟩,.start hw,rfl⟩
    have h' := hb _ (.step hp (.refl _)) hq' (par_lt _ _ _ _ hp)
    rw [e1_of_col hc] at h';omega
  | @step e s A L F u h hw ih =>
    rw [← List.append_assoc] at he hd hq hl hb
    obtain ⟨hc,hp⟩ := at_parent (h.located hloc) hs hw he hd
    have ht := path hq hl hp
    rcases ht.le.eq_or_lt with hq'|hq'
    · rw [hq',e1_of_col hc] at hr
      cases Nat.succ.inj hr
      exact ⟨_,_,_,_,_,rfl,hq',.inl h,.start hw,rfl⟩
    have h' := hb _ (.step hp (.refl _)) hq' (par_lt _ _ _ _ hp)
    rw [e1_of_col hc] at h'
    obtain ⟨V,C,k,G,H,he',hb',hG,hH,hF⟩ :=
      ih (front he) (e0_of_col hc) ht hq' (fun j hj h1 h2 =>
        hb j (.step hp hj) h1 (h2.trans (par_lt _ _ _ _ hp)))
    exact ⟨V,_,k,G,_,by rw [he',List.append_assoc],hb',hG,
      hH.step (s:=s) (by omega) hw,by rw [hF];rfl⟩

theorem higher_data (h : Path d A e F) (hloc : Badge.Located B d)
    (hs : standard (B ++ A ++ [(e,r+2,0)])) :
    let N := B ++ A ++ [(e,r+2,0)]
    let y := F (Om (idx (r+1)))
    cof y = .omega ∧ TRIO.seqlex (expand N 0) (expand N 1) ∧
    ∀ n, ∃ M, expand N (n+1) = B ++ M ∧ Single d M (fs y (natT n)) := by
  let N := B ++ A ++ [(e,r+2,0)]
  have hi : SInvX N := (sInvX_std' hs.1).resolve_left hs.2
  have hc : col N (B++A).length = (e,r+2,0) := Blocks.col_right _ [(e,r+2,0)] 0
  obtain ⟨q,hq⟩ := par1_exists hi.e00 hi.r01 (by rw [e1_of_col hc];omega : 0 < entry N 1 (B++A).length)
  have hh := pred_level hi hq
  rw [e1_of_col hc] at hh
  obtain ⟨L,C,k,G,H,he,hq',hg,hH,hF⟩ := h.factor hloc hi List.take_left (e0_of_col hc)
    (anc0_of_par _ _ _ _ hq) (par_lt _ _ _ _ hq) (by omega : entry N 1 q = r+1)
    (by intro j hj hj' _;have := par1_between hq j hj hj';rw [e1_of_col hc] at this;omega)
  subst F q A
  unfold N at hq
  rw [← List.append_assoc] at hq
  dsimp only [Function.comp_apply]
  rw [← List.append_assoc]
  have ne : H (Om (idx (r+1))) ≠ z := by
    intro hz
    have ht := (hH.diagonal 0).1
    rw [hz] at ht;contradiction
  have hv (n : Nat) :
      cof (G (H (Om (idx (r+1))))) = .omega ∧
      fs (G (H (Om (idx (r+1))))) (natT n) = G (H^[n+1] z) := by
    rcases hg with hg|⟨_,_,rfl,_⟩
    · have ht := hg.seq ne (hH.diagonal n).1 n
      rw [(hH.diagonal n).2] at ht
      exact ht
    exact hH.diagonal n
  refine ⟨(hv 0).1,?_,?_⟩
  · rw [expand_span hH _ hq,expand_span hH _ hq]
    simp [copies,lift_shift,TRIO.shiftr01]
    rw [← List.append_assoc];exact TRIO.seqlex_prefix hH.head.1 _
  intro n
  rw [expand_span hH _ hq,(hv n).2,List.append_assoc]
  refine ⟨_,rfl,?_⟩
  rcases hg with hg|⟨rfl,rfl,rfl,rfl⟩
  · exact hg.fill (hH.iterate _)
  exact iterate_one hH n

#print axioms Path.factor
#print axioms higher_data
end Ytosk.Inverse.Spire
