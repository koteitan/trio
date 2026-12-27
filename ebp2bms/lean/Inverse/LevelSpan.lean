import Inverse.LevelPath

/-! # The interval of columns copied at a positive finite level -/
namespace Ytosk.Inverse.Levels
open T Forest Groups Graft
open Principal (standard)
variable {P A B C M N L : Mat} {d i j k n r s q : Nat} {F G H : T → T} {x y b : T}

/-- From the row-1 parent of the final column through its row-0 ancestors. -/
inductive Span (r k : Nat) : Mat → Nat → (T → T) → Prop
  | start {L : Mat} {a : T} : Full (k+1) L a →
      Span r k ((k,r+1,0)::L) (k+1) (fun y => node r (app a y))
  | step {s d : Nat} {A L : Mat} {a : T} {H : T → T} : Span r k A d H → r < s →
      Full (d+1) L a →
      Span r k (A ++ (d,s+1,0)::L) (d+1) (fun y => H (node s (app a y)))

theorem Hole.factor (h : Hole P b A d F) (hs : SInvX N) (ha : Atomic P)
    (he : N.take A.length = A) (hd : entry N 0 A.length = d)
    (hq : Anc0 N q A.length) (hl : q < A.length) (hr : entry N 1 q = r+1)
    (hb : ∀ j, Anc0 N j A.length → q < j → j < A.length → r+1 < entry N 1 j) :
    ∃ B C k G H, A = B ++ C ∧ q = B.length ∧ Hole P b B k G ∧ Span r k C d H ∧
      F = G ∘ H := by
  have path {i p : Nat} (ht : Anc0 N q i) (hl : q < i) (hp : par N 0 i = some p) :
      Anc0 N q p := by
    cases ht with
    | refl => omega
    | step hh hv => rw [hp] at hh; cases hh; exact hv
  induction h with
  | root hw =>
    have hp := ((Seat.start hs ha (front he)).append hw.word he).parent hd
    have := Nat.eq_zero_of_le_zero (path hq hl hp).le
    rw [this,hs.r01 _ hs.e00] at hr; omega
  | @child s A d F L a h hw ih =>
    have hc : col N A.length = (d,s+1,0) := by
      rw [← col_take _ (by simp : A.length < (A ++ (d,s+1,0)::L).length),he]
      exact Blocks.col_right _ ((d,s+1,0)::L) 0
    have hp : par N 0 (A ++ (d,s+1,0)::L).length = some A.length := by
      obtain ⟨p,hp⟩ := h.seat hs ha (front he)
      have ht := congrArg List.length he
      simp only [List.length_take,List.length_append,List.length_cons] at ht
      have hx : Seat N A.length (d+1) (A ++ [(d,s+1,0)]).length := by
        simpa using hp.child hs (by omega) hc
      rw [← List.singleton_append,← List.append_assoc] at he hd ⊢
      exact (hx.append hw.word he).parent hd
    have ht := path hq hl hp
    rcases ht.le.eq_or_lt with hq'|hq'
    · rw [hq',e1_of_col hc] at hr
      cases Nat.succ.inj hr
      exact ⟨_,_,_,_,_,rfl,hq',h,.start hw,rfl⟩
    have h' := hb _ (.step hp (.refl _)) hq' (par_lt _ _ _ _ hp)
    rw [e1_of_col hc] at h'
    obtain ⟨B,C,k,G,H,he',hb',hG,hH,hF⟩ :=
      ih (front he) (e0_of_col hc) ht hq' (fun j hj h1 h2 =>
        hb j (.step hp hj) h1 (h2.trans (par_lt _ _ _ _ hp)))
    exact ⟨B,_,k,G,_,by rw [he',List.append_assoc],hb',hG,
      hH.step (s := s) (by omega) hw,by rw [hF]; rfl⟩

theorem Span.head (h : Span r k C d H) : C ≠ [] ∧ col C 0 = (k,r+1,0) ∧ k < d := by
  induction h with
  | start => exact ⟨by simp,rfl,by omega⟩
  | step h _ _ ih =>
    refine ⟨by simp,?_,by have := ih.2.2; omega⟩
    rw [← col_take _ (List.length_pos_iff.mpr ih.1),List.take_left]; exact ih.2.1

theorem Word.lift (h : Word d M x) (n : Nat) : Word (d+n) (liftBy n M) x := by
  induction h with
  | @ground d M x ht =>
    rw [show liftBy n (liftBy d M) = liftBy (d+n) M by
      simp [lift_shift,TRIO.shiftr01,Function.comp_def,Nat.add_assoc]]
    exact .ground ht
  | @cons r d L R x y hl hr ihl ihr =>
    rw [show d+1+n = d+n+1 by omega] at ihl
    simpa [lift_shift,TRIO.shiftr01] using Word.cons (r := r) ihl ihr

theorem Full.lift (h : Full d M x) (n : Nat) : Full (d+n) (liftBy n M) x := by
  induction h with
  | nil => rw [lift_nil]; exact .nil
  | @snoc r d L R x y hl hr ih =>
    have hx := hr.lift n
    rw [show d+1+n = d+n+1 by omega] at hx
    simpa [lift_shift,TRIO.shiftr01] using ih.snoc (r := r) hx

theorem Span.fill (h : Span r k C d H) (hw : Word d M x) : Word k (C++M) (H x) := by
  induction h generalizing M x with
  | start hf => rw [List.cons_append]; exact (hf.join hw).single _
  | step _ _ hf ih =>
    rw [List.append_assoc,List.cons_append]; exact ih ((hf.join hw).single _)

def copies (C : Mat) (e n : Nat) := (List.range n).flatMap (fun j => liftBy (j*e) C)

theorem Span.iterate (h : Span r k C d H) (n : Nat) :
    Word k (copies C (d-k) n) (H^[n] z) := by
  induction n with
  | zero => exact Word.nil _
  | succ n ih =>
    have ht := ih.lift (d-k)
    rw [Nat.add_sub_of_le h.head.2.2.le] at ht
    rw [Function.iterate_succ_apply']
    suffices copies C (d-k) (n+1) = C ++ liftBy (d-k) (copies C (d-k) n) by
      rw [this]; exact h.fill ht
    rw [copies,copies,Nat.add_comm n 1,List.range_add,List.flatMap_append,
      List.flatMap_map]
    simp [lift_shift,TRIO.shiftr01,List.map_flatMap,Function.comp_def,Nat.add_mul,
      Nat.add_left_comm,Nat.add_comm]

#print axioms Hole.factor
#print axioms Span.iterate
namespace Span
variable (h : Span r k C d H)
include h
theorem big (hx : x ≠ z) (hc : cof x = .big (idx r)) (n : Nat) :
    cof (H x) = .omega ∧ fs (H x) (natT n) =
      H (fs x ((fun u => H (fs x u))^[n] z)) := by
  have aux (a t : T) (hn : t ≠ z) (ht : cof t = .big (idx r)) :
      app a t ≠ z ∧ isSucc (app a t) = false ∧ cof (app a t) = .big (idx r) := by
    refine ⟨fun h => hn (app_eq_z h).2,?_,by rw [cof_app _ hn,ht]⟩
    rw [isSucc_app _ hn]
    exact Bool.eq_false_iff.mpr (fun h => by have := cof_of_isSucc h; rw [ht] at this; contradiction)
  induction h generalizing x with
  | @start L a _ =>
    unfold node
    obtain ⟨hn,hs,ht⟩ := aux a x hx hc
    have hg (m : Nat) : gam (idx r) (app a x) m =
        (fun u => psi (idx r) (app a (fs x u)) z)^[m] z := by
      induction m with
      | zero => rfl
      | succ m ih => rw [gam,ih,fs_app _ hx,Function.iterate_succ_apply']
    have hir : lt (idx r) (idx r) = false := Bool.eq_false_iff.mpr (lt_irrefl' _)
    refine ⟨?_,?_⟩
    · rw [cof,if_neg hn,if_neg (by rw [hs]; decide),ht]; simp [hir]
    rw [fs_psi_diag hn ht (lt_irrefl' _),hg,fs_app _ hx]
  | @step s d A L a H h hlt hs ih =>
    obtain ⟨hn,hs,ht⟩ := aux a x hx hc
    have hl : lt (idx r) (idx s) = true := idx_lt (by omega : r+1 < s+1)
    have he : cof (node s (app a x)) = .big (idx r) := by
      rw [node,cof,if_neg hn,if_neg (by rw [hs]; decide),ht]; simp [hl]
    have hf (t : T) : fs (node s (app a x)) t = node s (app a (fs x t)) := by
      rw [node,fs,if_neg hn,if_neg (by rw [hs]; decide),ht]
      simp only [hl,if_true,fs_app _ hx]; rfl
    simpa only [hf] using ih (by simp [node] : node s (app a x) ≠ z) he

theorem diagonal (n : Nat) :
    cof (H (Om (idx (r+1)))) = .omega ∧
    fs (H (Om (idx (r+1)))) (natT n) = H^[n+1] z := by
  simpa only [fs_idx,Function.iterate_succ_apply'] using
    h.big (x := Om (idx (r+1))) (by simp [Om]) (big_idx (r+1)) n
end Span

theorem expand_span (h : Span r k C d H) (B : Mat)
    (hp : par (B ++ C ++ [(d,r+2,0)]) 1 (B++C).length = some B.length) (n : Nat) :
    expand (B ++ C ++ [(d,r+2,0)]) n = B ++ copies C (d-k) n := by
  let N := B ++ C ++ [(d,r+2,0)]
  have hl := List.length_pos_iff.mpr h.head.1
  have he : N.length-1 = (B++C).length := by simp [N]
  have ht : TRIO.srow N (N.length-1) = 1 := by rw [he]; unfold N; rw [Sibling.row]; rfl
  have hc : col N (B++C).length = (d,r+2,0) := Blocks.col_right _ [(d,r+2,0)] 0
  have hb : col N B.length = (k,r+1,0) := by
    rw [← col_take _ (by simp; omega : B.length < (B++C).length),show N.take (B++C).length =
      B++C from List.take_left]
    exact (Blocks.col_right B C 0).trans h.head.2.1
  have hh : par N (TRIO.srow N (N.length-1)) (N.length-1) = some B.length := by
    rw [ht,he]; exact hp
  have hg (j : Nat) : TRIO.gcopy N B.length C.length (d-k) 0 j = liftBy (j*(d-k)) C := by
    rw [lift_shift,TRIO.shiftr01]
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hi' : i < C.length := by simpa using hi
    simp only [TRIO.gcopy,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_zero,
      ite_self,Nat.add_zero,← entry_eq]
    have hcol : col N (B.length+i) = C[i] := by
      rw [← col_take _ (by simp; omega : B.length+i < (B++C).length),
        show N.take (B++C).length = B++C from List.take_left, Blocks.col_right]
      simp [col,List.getD_eq_getElem?_getD,hi']
    exact congrArg (fun c => (c.1+j*(d-k),c.2)) hcol
  have hx : N.take B.length = B := by simp [N,List.append_assoc]
  change expand N n = _
  rw [expand_eq_gexp _ n (by simp [N]; omega) (fun h' => by
    have := h'.2.1; rw [he,← entry_eq,e1_of_col hc] at this; omega) hh,ht,he]
  simp only [← entry_eq,e0_of_col hb,e0_of_col hc]
  simp [TRIO.gexp,hx,TRIO.gcopies,hg,copies]

#print axioms Span.diagonal
#print axioms expand_span
end Ytosk.Inverse.Levels
