import Inverse.WeakSeriesCut

/-! # Reading a block followed by another column at depth two -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Blocks
open Copies (Prefix)
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)
open Upper (threshold)
open Levels (Seat node)
variable {ρ : Valn}



open Upper (Bound)
open Googology.Notation.ExBuchholz


structure Window (P R N : Mat) : Prop where
  take : N.take (P++R).length = P++R
  next : (P++R).length < N.length → entry N 0 (P++R).length = 2

namespace Window
variable (h : Window P R N)
include h

theorem le : (P++R).length ≤ N.length := by
  have ht := congrArg List.length h.take
  rw [List.length_take] at ht;omega

theorem pre : N.take P.length = P := by
  have he := congrArg (List.take P.length) h.take
  rw [List.take_take,min_eq_left (by simp),List.take_left] at he;exact he

theorem front (hs : standard N) : standard (P++R) := by
  rw [← h.take];exact Sibling.take hs

theorem col_eq (hi : i < (P++R).length) : col N i = col (P++R) i := by
  rw [← col_take _ hi,h.take]

theorem start (hr : Block R) : col N P.length = (1,1,0) := by
  rw [h.col_eq (by simp [hr.pos])]
  exact (show col (P ++ R) (P.length+0) = _ by rw [Ytosk.Inverse.Blocks.col_right];exact hr.head)

theorem deep (hr : Block R) (he : P.length < i) (hi : i < (P++R).length) : 2 ≤ entry N 0 i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le he.le
  rw [← entry_take _ _ hi,h.take,Ytosk.Inverse.Blocks.ent_right]
  rw [List.length_append] at hi
  exact hr.rest _ (by omega) (by omega)

theorem seat (hr : Block R) (ha : Atomic P) (hs : standard N) :
    Woods.Seat N P.length 2 (P++R).length := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have := h.le
  have := hr.pos
  have hl := List.length_append (as:=P) (bs:=R)
  exact ((Woods.Seat.start hi ha h.pre).child hi (by omega) (h.start hr)).advance
    (by omega) (by omega) (fun j hj hl => h.deep hr hj hl)

theorem kids (hr : Block R) (he : P.length < i) (hi : i < (P++R).length) :
    children N i = children (P++R) i := by
  apply children_eq_of (children_sorted _ _)
  intro j
  rw [mem_children_iff]
  by_cases hj : j < (P++R).length
  · rw [← par_take _ _ _ hj,h.take];simp only [hj,hj.trans_le h.le,true_and]
  simp only [hj,false_and,iff_false]
  rintro ⟨hl,hp⟩
  obtain ⟨_,hg,hm⟩ := (par0_spec _).mp hp
  have := h.deep hr he hi
  have := h.next (by omega)
  rcases (le_of_not_gt hj).eq_or_lt with rfl|hj
  · omega
  have := hm _ hi hj;omega

end Window

structure Face (R : Mat) (t : T) : Prop where
  block : Block R
  read : ∀ {P N : Mat} {ρ : Valn}, Window P R N → Atomic P → standard N → Cons N ρ →
    (∀ j k, P.length ≤ j → j < (P++R).length → upg N j = some k → P.length ≤ k) ∧
    ρ.v P.length = one ∧
    (children (P++R) P.length).map (cnt N ρ P.length) = summands t

open Quad in
theorem quad_face : Face Quad.block threshold := by
  refine ⟨Quad.block_ok,?_⟩
  intro P N ρ h ha hs hc
  have hl : (Quad.limit P).length ≤ N.length := h.le
  have hq := Quad.len P
  have he : ∀ i, i < (Quad.limit P).length → col N i = col (Quad.limit P) i := fun _ hi => h.col_eq hi
  obtain ⟨h1,h2,h3,h4⟩ := Quad.cols P
  rw [← he _ (by omega)] at h1 h2 h3 h4
  have hf : standard (Quad.limit P) := h.front hs
  have hk : ∀ i, P.length < i → i < (Quad.limit P).length → children N i = children (Quad.limit P) i :=
    fun _ he hi => h.kids Quad.block_ok he hi
  constructor
  · intro j k hj hu hv
    change j < (Quad.limit P).length at hu
    by_cases hh : j+1 < (Quad.limit P).length
    · rw [← upg_take _ hh,show N.take (Quad.limit P).length = Quad.limit P from h.take] at hv
      exact (Quad.boundary ha hf).after _ _ hj hu hv
    rw [show j = P.length+3 by omega,upg,if_pos (.inl (e1_of_col h4))] at hv
    contradiction
  change _ ∧ (children (Quad.limit P) _).map _ = _
  rw [(Quad.kids ha hf).2.1,List.map_singleton]
  suffices ρ.v P.length = one ∧ cnt N ρ P.length (P.length+1) = threshold by
    rw [this.2];exact ⟨this.1,rfl⟩
  have hi := (sInvX_std' hs.1).resolve_left hs.2

  obtain ⟨_,hp,_,hp',_,hp''⟩ := parents ha hf
  obtain ⟨_,_,hk',hk'',hk3⟩ := Quad.kids ha hf
  obtain ⟨hu,_,hu',_⟩ := upgrades ha hf
  have hpar (i : Nat) (hi : i < (limit P).length) : par (limit P) 1 i = par N 1 i := by
    rw [← par_take N _ _ hi,show N.take (limit P).length = limit P from h.take]
  rw [hpar _ (by omega)] at hp hp' hp''
  have hup (i : Nat) (hi : i+1 < (limit P).length) : upg (limit P) i = upg N i := by
    rw [← upg_take N hi,show N.take (limit P).length = limit P from h.take]
  rw [hup _ (by omega)] at hu hu'
  rw [← hk _ (by omega) (by omega)] at hk' hk'' hk3
  have hroot : ρ.v 0 = z := by
    rw [(hc _ (by omega : 0 < N.length)).2,vRhs,if_pos (hi.r01 _ hi.e00)]
  obtain ⟨ho,hv⟩ := hc P.length (by omega)
  obtain ⟨ho',hv'⟩ := hc (P.length+1) (by omega)
  obtain ⟨ho'',hv''⟩ := hc (P.length+2) (by omega)
  obtain ⟨ho3,hv3⟩ := hc (P.length+3) (by omega)
  rw [vRhs,e1_of_col h1,e2_of_col h1,if_neg (by decide),if_pos rfl,hp,vOpt,hroot,hu] at hv
  rw [vRhs,e1_of_col h2,e2_of_col h2,if_neg (by decide),if_neg (by decide),hp',vOpt,hv,
    hk',List.map_cons,List.map_singleton,bumpTerm,if_neg (by rw [h3,bump,e1_of_col h2];simp),
    bumpTerm,if_neg (by rw [h4,bump,e1_of_col h2];simp)] at hv'
  rw [vRhs,e1_of_col h3,e2_of_col h3,if_neg (by decide),if_pos rfl,
    hp'',vOpt,hv,hu'] at hv''
  simp only [hv'] at hv''
  rw [vRhs,if_pos (e1_of_col h4)] at hv3
  have ht : topped N (P.length+1) = false := by
    simp [topped,hk',h4,bump,e1_of_col h2]
  refine ⟨hv,?_⟩
  rw [
    cnt,if_neg (by rw [h2,bump,e1_of_col h1];simp),if_neg (by rw [ht];simp),
    ho',oRhs,hv',hk',List.map_cons,List.map_singleton,Lift.clean (e2_of_col h3),ho'',oRhs,hv'',hk'',
    Lift.clean (e2_of_col h4),ho3,oRhs,hv3,hk3]
  rfl


theorem add_kid {c : Nat × Nat × Nat} (hp : par (M++[c]) 0 M.length = some i) :
    children (M++[c]) i = children M i ++ [M.length] := by
  apply children_eq_of
  · exact List.pairwise_append.mpr ⟨children_sorted _ _,by simp,
      fun j hj k hk => by rw [List.mem_singleton.mp hk];exact (mem_children hj).2⟩
  intro j
  rw [List.mem_append,List.mem_singleton,mem_children_iff,List.length_append,List.length_singleton]
  rcases lt_trichotomy j M.length with hj|rfl|hj
  · rw [← par_take _ _ _ hj,List.take_left];simp [hj,hj.ne,show j < M.length+1 by omega]
  · simp [hp]
  simp [hj.ne',show ¬j < M.length+1 by omega,hj.not_gt]

theorem more (hr : Block R) (r : Nat) : Block (R++[(2,r,0)]) := by
  have := hr.pos
  refine ⟨by simp,?_,?_⟩
  · rw [← col_take _ hr.pos,List.take_left];exact hr.head
  intro j hj hl
  by_cases h : j < R.length
  · rw [← entry_take _ _ h,List.take_left];exact hr.rest _ hj h
  simp only [List.length_append,List.length_singleton] at hl
  rw [show j = R.length by omega,e0_of_col (show col (R++[(2,r,0)]) R.length = (2,r,0)
    from Ytosk.Inverse.Blocks.col_right R [(2,r,0)] 0)]

namespace Window
variable (h : Window P (R++[(2,r,0)]) N)
include h

theorem snoc : N.take ((P++R).length+1) = (P++R)++[(2,r,0)] := by
  have ht := h.take
  rw [← List.append_assoc,List.length_append,List.length_singleton] at ht;exact ht

theorem last : col N (P++R).length = (2,r,0) := by
  rw [← col_take _ (Nat.lt_succ_self _),h.snoc];exact Ytosk.Inverse.Blocks.col_right _ [(2,r,0)] 0

theorem prev : Window P R N := by
  refine ⟨?_,fun _ => e0_of_col h.last⟩
  have ht := congrArg (List.take (P++R).length) h.snoc
  rw [List.take_take,min_eq_left (Nat.le_succ _),List.take_left] at ht;exact ht

theorem span : (P++R).length < N.length := by
  have he := h.le
  rw [← List.append_assoc,List.length_append,List.length_singleton] at he;exact he

theorem plain (ha : Atomic P) (hs : standard N) (hr : Block R) (hl : r ≤ 1) :
    upg N (P++R).length = none ∧ ∀ {ρ}, Cons N ρ → ρ.v (P++R).length = natT r := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hc := h.last
  have ht := h.span
  interval_cases r
  · rw [upg,if_pos (.inl (e1_of_col hc))]
    exact ⟨rfl,fun hu => by rw [(hu _ ht).2,vRhs,if_pos (e1_of_col hc)];rfl⟩
  have he := h.prev.seat hr ha hs
  have hp := he.parent_one hi ht hc
  have hu : upg N (P++R).length = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro k hk
    obtain ⟨m,hm,_,hx,hv⟩ := upg_spec hk
    rw [hp] at hm;cases hm
    rcases hv with rfl|⟨hv,_⟩
    · have hh := h.next
      rw [← List.append_assoc,List.length_append,List.length_singleton] at hh
      have hg := e0_of_col hx
      rw [hi.e00] at hg
      by_cases hy : (P++R).length+1 < N.length
      · have := hh hy;omega
      rw [upg,if_pos (.inr (.inr (by omega)))] at hk;contradiction
    have := e2_of_col hx;rw [(he.child hi ht hc).clean _ hv] at this;omega
  refine ⟨hu,?_⟩
  intro ρ hv
  have hz : ρ.v 0 = z := by rw [(hv _ (by omega : 0 < N.length)).2,vRhs,if_pos (hi.r01 _ hi.e00)]
  rw [(hv _ ht).2,vRhs,e1_of_col hc,e2_of_col hc,if_neg (by decide),if_pos rfl,hp,vOpt,hz,hu]
  rfl

end Window


theorem Face.add (f : Face R t) (hl : r ≤ 1) :
    Face (R++[(2,r,0)]) (app t (Om (natT r))) := by
  refine ⟨more f.block r,?_⟩
  intro P N ρ h ha hs hc
  obtain ⟨hu,hv,hk⟩ := f.read h.prev ha hs hc
  obtain ⟨hx,hy⟩ := h.plain ha hs f.block hl
  refine ⟨?_,hv,?_⟩
  · intro j k hj hh he
    rw [← List.append_assoc,List.length_append,List.length_singleton] at hh
    rcases (Nat.lt_succ_iff.mp hh).eq_or_lt with rfl|hg
    · rw [hx] at he;contradiction
    exact hu _ _ hj hg he
  have hp := (h.prev.seat f.block ha hs).parent (e0_of_col h.last)
  rw [← par_take _ _ _ (Nat.lt_succ_self _),h.snoc] at hp
  have hh := f.block.pos
  have he : children N (P++R).length = [] := by
    rw [h.kids (more f.block r) (by simp [hh]) (by simp)]
    apply children_eq_of (by simp)
    intro j
    simp only [List.not_mem_nil,iff_false,List.length_append,List.length_singleton]
    rintro ⟨hi,hp⟩
    have := par_lt _ _ _ _ hp
    omega
  rw [← List.append_assoc,add_kid hp,List.map_append,hk,List.map_singleton,summands_app,
    Lift.clean (e2_of_col h.last),(hc _ h.span).1,oRhs,he,hy hc]
  interval_cases r <;> rfl

#print axioms Face.add
#print axioms quad_face
end Blocks
end Ytosk.Inverse.Weak

