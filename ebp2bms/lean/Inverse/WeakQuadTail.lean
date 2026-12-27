import Inverse.WeakQuadStandard

/-! # Attaching a shifted countable forest inside the four-column block -/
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

namespace Quad
open Copies (Prefix)
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)
open Upper (threshold)
open Levels (Seat node)
variable {ρ : Valn}

open Groups (slice slice_length slice_shift liftBy)
namespace Tail

def put (P M : Mat) := slice 1 (limit P) M

theorem len (P M : Mat) : (put P M).length = (limit P).length + M.length :=
  slice_length _ _ _

theorem take (P M : Mat) : (put P M).take (limit P).length = limit P := by
  rw [put,slice_shift,List.take_left]

theorem pre (P M : Mat) : (put P M).take P.length = P := by
  rw [put,slice_shift,limit,List.append_assoc,List.take_left]

theorem front (hs : standard (put P M)) : standard (limit P) := by
  rw [← take P M];exact Sibling.take hs

theorem ground (P : Mat) (ht : Tree M x) : Woods.Ground (put P M) (limit P) M 1 :=
  ⟨(len _ _).ge,by rw [← len,List.take_length];rfl,by rw [Quad.len];omega,Tower.inv ht,
    by rw [len];intro h;omega⟩

theorem layout (P M : Mat) : col (put P M) P.length = (1,1,0) ∧
    col (put P M) (P.length+1) = (2,2,1) ∧ col (put P M) (P.length+2) = (3,2,0) ∧
    col (put P M) (P.length+3) = (3,0,0) := by
  have he (i : Nat) (hi : i < (limit P).length) : col (put P M) i = col (limit P) i := by
    rw [← col_take _ hi,take]
  have := Quad.len P
  rw [he _ (by omega),he _ (by omega),he _ (by omega),he _ (by omega)]
  exact cols P

theorem shape (M : Mat) : Block (block ++ TRIO.shiftr01 2 0 M) := by
  refine ⟨by simp [block],rfl,?_⟩
  intro j hj hl
  by_cases h : j < block.length
  · rw [← entry_take _ _ h,List.take_left];exact block_ok.rest _ hj h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [List.length_append] at hl
  rw [Blocks.ent_right]
  have hi : i < M.length := by simpa [TRIO.shiftr01] using hl
  rw [← Groups.lift_shift]
  have := Woods.lift_entry 2 hi
  omega

theorem large (hg : Fixed.Large P) (M : Mat) : Fixed.Large (put P M) := by
  rw [put,slice_shift,limit,List.append_assoc];exact Blocks.large hg (shape M)

theorem seat (ha : Atomic P) (hs : standard (put P M)) :
    Woods.Seat (put P M) P.length 2 (limit P).length := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hl := len P M
  have hh := Quad.len P
  obtain ⟨h1,h2,h3,h4⟩ := layout P M
  have he := Woods.Seat.start hi ha (pre P M)
  apply (he.child hi (by omega) h1).advance (by omega) (by omega)
  intro k hk hl
  rcases show k = P.length+1 ∨ k = P.length+2 ∨ k = P.length+3 by omega with rfl|rfl|rfl
  · rw [e0_of_col h2]
  · rw [e0_of_col h3];decide
  rw [e0_of_col h4];decide

section
variable (ha : Atomic P) (hs : standard (put P M)) (ht : Tree M x)
include ha hs ht

theorem late {i j : Nat} (hj : (limit P).length ≤ j) (hl : j < (put P M).length)
    (hp : par (put P M) 0 j = some i) : i = P.length ∨ (limit P).length ≤ i := by
  have hd := (ground P ht).at_row_pos hj (by rwa [← len])
  have h1 := e0_of_col (layout P M).1
  obtain ⟨_,hi,he⟩ := (par0_spec _).mp hp
  rcases lt_trichotomy i P.length with h|h|h
  · have := he P.length h (by rw [Quad.len] at hj;omega);omega
  · exact .inl h
  right
  by_contra! hn
  have hh := (seat ha hs).after i h hn
  have h0 : entry (put P M) 0 (limit P).length = 2 := by
    have := (ground P ht).at_row (i:=0) (by rw [len] at hl;omega)
    rw [Nat.add_zero,(Tower.inv ht).e00] at this; exact this
  rcases hj.eq_or_lt with rfl|h'
  · omega
  have := he _ hn h';omega

theorem boundary : Boundary (put P M) P.length := by
  have hb := Quad.boundary ha (front hs)
  have hl := len P M
  have hv := Quad.len P
  have hp := List.length_pos_iff.mpr ha.1
  refine ⟨hp,by omega,?_,?_,?_⟩
  · rw [← upg_take _ (by omega : P.length-1+1 < (limit P).length),take];exact hb.prev
  · intro j k hj hh hu
    by_cases h : j+1 < (limit P).length
    · rw [← upg_take _ h,take] at hu
      exact hb.after _ _ hj (by omega) hu
    by_cases hy : (limit P).length ≤ j
    · have := ((ground P ht).source hy (by omega) hu).1;omega
    rw [show j = P.length+3 by omega,upg,if_pos (.inl (e1_of_col (layout P M).2.2.2))] at hu
    contradiction
  intro j i hj hh he
  by_cases h : j < (limit P).length
  · rw [← par_take _ _ _ h,take] at he
    exact hb.children _ _ hj h he
  have := late ha hs ht (le_of_not_gt h) hh he
  omega


theorem kids (hi : i < (limit P).length) (hn : i ≠ P.length) :
    children (put P M) i = children (limit P) i := by
  apply children_eq_of (children_sorted _ _)
  intro j
  rw [mem_children_iff]
  by_cases hj : j < (limit P).length
  · rw [← par_take _ _ _ hj,take];simp [hj,show j < (put P M).length by rw [len];omega]
  simp only [hj,false_and,iff_false]
  rintro ⟨hl,hp⟩
  exact hi.not_ge ((late ha hs ht (le_of_not_gt hj) hl hp).resolve_left hn)

theorem root : children (put P M) 0 = children P 0 ++ [P.length] := by
  rw [kids ha hs ht (by rw [Quad.len];omega) (List.length_pos_iff.mpr ha.1).ne]
  exact (Quad.kids ha (front hs)).1

theorem inside (hc : Cons (put P M) ρ) :
    (children (put P M) P.length).map (cnt (put P M) ρ P.length) =
      cnt (put P M) ρ P.length (P.length+1) :: summands x := by
  have he := (ground P ht).terms (seat ha hs) ht hc
  let N := put P M
  have hv : children N P.length = children (limit P) P.length ++
      Woods.list N P.length (limit P).length ((limit P).length+M.length) := by
    apply eq_of_sorted_mem _ _ (children_sorted _ _)
    · refine List.pairwise_append.mpr ⟨children_sorted _ _,Woods.sorted ..,?_⟩
      intro j hj i hi
      exact (mem_children hj).2.trans_le (Woods.mem.mp hi).2.1
    intro j
    have hl : N.length = _ := len P M
    rw [mem_children_iff,List.mem_append,mem_children_iff,Woods.mem,hl]
    by_cases hj : j < (limit P).length
    · unfold N;rw [← par_take _ _ _ hj,take];simp [hj,show j < (limit P).length+M.length by omega]
    simp [hj,le_of_not_gt hj];tauto
  rw [hv,(Quad.kids ha (front hs)).2.1,List.singleton_append,List.map_cons]
  exact congrArg (_ :: ·) he


theorem first (hc : Cons (put P M) ρ) : ρ.v P.length = one ∧
    cnt (put P M) ρ P.length (P.length+1) = threshold := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hl := len P M
  have hq := Quad.len P
  obtain ⟨h1,h2,h3,h4⟩ := layout P M
  obtain ⟨_,hp,_,hp',_,hp''⟩ := parents ha (front hs)
  obtain ⟨_,_,hk',hk'',hk3⟩ := Quad.kids ha (front hs)
  obtain ⟨hu,_,hu',_⟩ := upgrades ha (front hs)
  have hpar (i : Nat) (hi : i < (limit P).length) : par (limit P) 1 i = par (put P M) 1 i := by
    rw [← par_take (put P M) _ _ hi,take]
  rw [hpar _ (by omega)] at hp hp' hp''
  have hup (i : Nat) (hi : i+1 < (limit P).length) : upg (limit P) i = upg (put P M) i := by
    rw [← upg_take (put P M) hi,take]
  rw [hup _ (by omega)] at hu hu'
  rw [← kids ha hs ht (by omega) (by omega)] at hk' hk'' hk3
  have hroot : ρ.v 0 = z := by
    rw [(hc _ (by omega : 0 < (put P M).length)).2,vRhs,if_pos (hi.r01 _ hi.e00)]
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
  have ht : topped (put P M) (P.length+1) = false := by
    simp [topped,hk',h4,bump,e1_of_col h2]
  refine ⟨hv,?_⟩
  rw [
    cnt,if_neg (by rw [h2,bump,e1_of_col h1];simp),if_neg (by rw [ht];simp),
    ho',oRhs,hv',hk',List.map_cons,List.map_singleton,Lift.clean (e2_of_col h3),ho'',oRhs,hv'',hk'',
    Lift.clean (e2_of_col h4),ho3,oRhs,hv3,hk3]
  rfl

theorem value (hc : Cons (put P M) ρ) (ho : isOT (part (app threshold x)) = true) :
    cnt (put P M) ρ 0 P.length = part (app threshold x) := by
  have hl := len P M
  have hq := Quad.len P
  obtain ⟨hv,he⟩ := first ha hs ht hc
  rw [Lift.clean (e2_of_col (layout P M).1),(hc P.length (by omega)).1,oRhs,hv,
    inside ha hs ht hc,he]
  have hf : Form (app (sumN [threshold]) x) := by
    rw [show sumN [threshold] = threshold by decide]
    exact .of_ot (isOT_arg ho)
  rw [show threshold :: summands x = [threshold] ++ summands x by rfl,Weak.fold hf,
    show sumN [threshold] = threshold by decide]
  exact sf_ot ho

end

theorem raw (s : Base P b) (h : Low.Large P (app threshold x)) (hs : standard (put P M))
    (ht : Tree M x) (ho : isOT (part (app threshold x)) = true) :
    Snoc.arg (put P M) = app (Snoc.arg P) (part (app threshold x)) := by
  have he := prefix_terms (boundary s.atomic hs ht) (pre P M)
    hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  unfold Snoc.arg
  rw [root s.atomic hs ht,List.map_append,he,List.map_singleton,
    value s.atomic hs ht (consistent hs.1 hs.2) ho]
  exact Weak.fold ((raw_form _).append (.of_ot ho) h)

#print axioms raw
end Tail
end Quad
end Ytosk.Inverse.Weak
