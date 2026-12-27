import Inverse.WeakQuadBuild

/-! # Reading a last (210) beyond the Fan block -/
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


namespace End
open Low (Large)

def band := block ++ [(2,1,0)]
def put (P : Mat) := limit P ++ [(2,1,0)]
def bound := app threshold (Om one)
def arg (b : T) := app b (part bound)
def ceiling (b : T) := psi z (arg b) z

theorem form (P : Mat) : put P = P ++ band := List.append_assoc .. 

theorem shape : Block band := by
  refine ⟨by decide,rfl,fun j hj hl => ?_⟩
  change j < 5 at hl
  interval_cases j <;> decide

theorem len (P : Mat) : (put P).length = (limit P).length+1 := by simp [put]

theorem take (P : Mat) : (put P).take (limit P).length = limit P := List.take_left

theorem pre (P : Mat) : (put P).take P.length = P := by rw [form,List.take_left]

theorem front (hs : standard (put P)) : standard (limit P) := by
  rw [← take P];exact Sibling.take hs

theorem last (P : Mat) : col (put P) (limit P).length = (2,1,0) :=
  Blocks.col_right _ [(2,1,0)] 0

theorem layout (P : Mat) : col (put P) P.length = (1,1,0) ∧
    col (put P) (P.length+1) = (2,2,1) ∧ col (put P) (P.length+2) = (3,2,0) ∧
    col (put P) (P.length+3) = (3,0,0) := by
  have he (i : Nat) (hi : i < (limit P).length) : col (put P) i = col (limit P) i := by
    rw [← col_take _ hi,take]
  have := Quad.len P
  rw [he _ (by omega),he _ (by omega),he _ (by omega),he _ (by omega)]
  exact cols P

theorem seat (ha : Atomic P) (hs : standard (put P)) :
    Woods.Seat (put P) P.length 2 (limit P).length := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hl := len P
  have hh := Quad.len P
  obtain ⟨h1,h2,h3,h4⟩ := layout P
  have he := Woods.Seat.start hi ha (pre P)
  apply (he.child hi (by omega) h1).advance (by omega) (by omega)
  intro k hk hl
  rcases show k = P.length+1 ∨ k = P.length+2 ∨ k = P.length+3 by omega with rfl|rfl|rfl
  · rw [e0_of_col h2]
  · rw [e0_of_col h3];decide
  rw [e0_of_col h4];decide

section
variable (ha : Atomic P) (hs : standard (put P))
include ha hs


theorem parents : par (put P) 0 (limit P).length = some P.length ∧
    par (put P) 1 (limit P).length = some 0 := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have h1 := (layout P).1
  have h2 := last P
  have hh := Quad.len P
  have hp := (seat ha hs).parent (e0_of_col h2)
  have hq := (Woods.Seat.start hi ha (pre P)).parent (e0_of_col h1)
  refine ⟨hp,?_⟩
  rw [par,hp,climb,if_neg (by rw [e1_of_col h1,e1_of_col h2];decide),hq]
  rw [hh] at h2 ⊢
  rw [climb,if_pos (by rw [hi.r01 _ hi.e00,e1_of_col h2];decide)]

theorem late {i j : Nat} (hj : (limit P).length ≤ j) (hl : j < (put P).length)
    (hp : par (put P) 0 j = some i) : i = P.length := by
  rw [len] at hl
  rw [show j = (limit P).length by omega,(parents ha hs).1] at hp
  exact (Option.some.inj hp).symm

theorem boundary : Boundary (put P) P.length := by
  have hb := Quad.boundary ha (front hs)
  have hl := len P
  have hv := Quad.len P
  have hp := List.length_pos_iff.mpr ha.1
  refine ⟨hp,by omega,?_,?_,?_⟩
  · rw [← upg_take _ (by omega : P.length-1+1 < (limit P).length),take];exact hb.prev
  · intro j k hj hh hu
    by_cases h : j+1 < (limit P).length
    · rw [← upg_take _ h,take] at hu
      exact hb.after _ _ hj (by omega) hu
    by_cases hy : (limit P).length ≤ j
    · rw [upg,if_pos (.inr (.inr (by omega)))] at hu;contradiction
    rw [show j = P.length+3 by omega,upg,if_pos (.inl (e1_of_col (layout P).2.2.2))] at hu
    contradiction
  intro j i hj hh he
  by_cases h : j < (limit P).length
  · rw [← par_take _ _ _ h,take] at he
    exact hb.children _ _ hj h he
  have := late ha hs (le_of_not_gt h) hh he
  omega


theorem kids (_hi : i < (limit P).length) (hn : i ≠ P.length) :
    children (put P) i = children (limit P) i := by
  apply children_eq_of (children_sorted _ _)
  intro j
  rw [mem_children_iff]
  by_cases hj : j < (limit P).length
  · rw [← par_take _ _ _ hj,take];simp [hj,show j < (put P).length by rw [len];omega]
  simp only [hj,false_and,iff_false]
  rintro ⟨hl,hp⟩
  exact hn (late ha hs (le_of_not_gt hj) hl hp)

theorem root : children (put P) 0 = children P 0 ++ [P.length] := by
  rw [kids ha hs (by rw [Quad.len];omega) (List.length_pos_iff.mpr ha.1).ne]
  exact (Quad.kids ha (front hs)).1

theorem first (hc : Cons (put P) ρ) : ρ.v P.length = one ∧
    cnt (put P) ρ P.length (P.length+1) = threshold := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hl := len P
  have hq := Quad.len P
  obtain ⟨h1,h2,h3,h4⟩ := layout P
  obtain ⟨_,hp,_,hp',_,hp''⟩ := Quad.parents ha (front hs)
  obtain ⟨_,_,hk',hk'',hk3⟩ := Quad.kids ha (front hs)
  obtain ⟨hu,_,hu',_⟩ := upgrades ha (front hs)
  have hpar (i : Nat) (hi : i < (limit P).length) : par (limit P) 1 i = par (put P) 1 i := by
    rw [← par_take (put P) _ _ hi,take]
  rw [hpar _ (by omega)] at hp hp' hp''
  have hup (i : Nat) (hi : i+1 < (limit P).length) : upg (limit P) i = upg (put P) i := by
    rw [← upg_take (put P) hi,take]
  rw [hup _ (by omega)] at hu hu'
  rw [← kids ha hs (by omega) (by omega)] at hk' hk'' hk3
  have hroot : ρ.v 0 = z := by
    rw [(hc _ (by omega : 0 < (put P).length)).2,vRhs,if_pos (hi.r01 _ hi.e00)]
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
  have ht : topped (put P) (P.length+1) = false := by
    simp [topped,hk',h4,bump,e1_of_col h2]
  refine ⟨hv,?_⟩
  rw [
    cnt,if_neg (by rw [h2,bump,e1_of_col h1];simp),if_neg (by rw [ht];simp),
    ho',oRhs,hv',hk',List.map_cons,List.map_singleton,Lift.clean (e2_of_col h3),ho'',oRhs,hv'',hk'',
    Lift.clean (e2_of_col h4),ho3,oRhs,hv3,hk3]
  rfl


theorem value (hc : Cons (put P) ρ) : cnt (put P) ρ 0 P.length = part bound := by
  have hl := len P
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hq := Quad.len P
  have hk := children_split_x hl.symm (mem_children_iff.mpr ⟨by omega,(parents ha hs).1⟩)
  rw [← children_take,take,(Quad.kids ha (front hs)).2.1] at hk
  obtain ⟨hv,he⟩ := first ha hs hc
  have hroot : ρ.v 0 = z := by
    rw [(hc _ (by omega : 0 < (put P).length)).2,vRhs,if_pos (hi.r01 _ hi.e00)]
  obtain ⟨ho',hv'⟩ := hc (limit P).length (by omega)
  have h2 := last P
  have hu : upg (put P) (limit P).length = none := by rw [upg,if_pos (.inr (.inr hl.symm))]
  rw [vRhs,e1_of_col h2,e2_of_col h2,if_neg (by decide),if_pos rfl,(parents ha hs).2,vOpt,hroot,hu] at hv'
  rw [Lift.clean (e2_of_col (layout P).1),(hc P.length (by omega)).1,oRhs,hv,hk,
    List.map_append,List.map_singleton,List.map_singleton,he,Lift.clean (e2_of_col h2),
    ho',oRhs,hv',children_last_nil hl.symm]
  rfl
end

theorem raw (s : Base P b) (h : Large P bound) (hs : standard (put P)) :
    Snoc.arg (put P) = arg (Snoc.arg P) := by
  have he := prefix_terms (boundary s.atomic hs) (pre P)
    hs.1 hs.2 s.tree.data.1 s.tree.data.2.1
  unfold Snoc.arg
  rw [root s.atomic hs,List.map_append,he,List.map_singleton,value s.atomic hs (consistent hs.1 hs.2)]
  exact Weak.fold ((raw_form _).append (.of_ot (by decide : isOT (part bound) = true)) h)

theorem limit_expand (ha : Atomic P) (hs : standard (put P)) (n : Nat) :
    expand (put P) n = (List.range n).flatMap (fun k =>
      (limit P).map (fun c => (c.1+k*2,c.2))) := by
  have hlen := len P
  have := Quad.len P
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hp := List.length_pos_iff.mpr ha.1
  have hr := (parents ha hs).2
  have he : (put P).length - 1 = (limit P).length := by omega
  have ht : TRIO.srow (put P) ((put P).length - 1) = 1 := by
    rw [he]; unfold TRIO.srow
    rw [← entry_eq,← entry_eq,e2_of_col (last P),e1_of_col (last P)]
    rfl
  have hx : par (put P) (TRIO.srow (put P) ((put P).length - 1)) ((put P).length - 1) =
      some 0 := by rwa [ht,he]
  rw [expand_eq_gexp _ n (by omega) (fun h => by
    have := h.1; rw [he,← entry_eq,e0_of_col (last P)] at this; contradiction) hx, ht,he]
  have hc (k : Nat) : TRIO.gcopy (put P) 0 ((limit P).length) 2 0 k =
      (limit P).map (fun c => (c.1+k*2,c.2)) := by
    apply List.ext_getElem (by simp)
    intro j _ hj
    have hl : j < (limit P).length := by simpa using hj
    unfold TRIO.gcopy
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.mul_zero,
      Nat.zero_add,ite_self,Nat.add_zero,← entry_eq]
    have hcol : col (put P) j = (limit P)[j] := by
      rw [← col_take _ hl,put,List.take_left]
      simp [col,List.getD_eq_getElem?_getD,hl]
    exact congrArg (fun c => (c.1+k*2,c.2)) hcol
  simp [← entry_eq,hi.e00,e0_of_col (last P),TRIO.gexp,TRIO.gcopies,hc]

theorem limit_step (ha : Atomic P) (hs : standard (put P)) (n : Nat) :
    expand (put P) (n+1) = Tail.put P (expand (put P) n) := by
  rw [limit_expand ha hs,limit_expand ha hs, Nat.add_comm n 1, List.range_add,
    List.flatMap_append,List.flatMap_map,Tail.put,Groups.slice_shift,TRIO.shiftr01,List.map_flatMap]
  simp [Function.comp_def,Nat.add_mul,Nat.add_comm,Nat.add_left_comm]


def tower (b : T) : Nat → T
  | 0 => z
  | n+1 => Tail.image b (tower b n)

theorem below (b : T) (n : Nat) : Tail.Below b (tower b n) := by
  induction n with
  | zero => exact Tail.Below.of_le (z_le _)
  | succ n ih =>
    intro y hy
    rcases le_or_gt y (tower b n) with h|h
    · exact ih _ h
    exact hy.trans_lt (Low.val_lt b (Tail.mono h))

theorem limit_cof (b : T) : cof (ceiling b) = .omega := by
  have hn : arg b ≠ z := fun he => (show part bound ≠ z by decide) (app_eq_z he).2
  have hh : isSucc (arg b) = false := by
    rw [arg,isSucc_app _ (by decide : part bound ≠ z)]; rfl
  rw [ceiling,cof,if_neg hn,if_neg (by rw [hh]; decide),arg,
    cof_app _ (by decide : part bound ≠ z)]
  rfl

theorem limit_fs_eq (b : T) (n : Nat) : fs (ceiling b) (natT n) = tower b (n+1) := by
  have hn : arg b ≠ z := fun he => (show part bound ≠ z by decide) (app_eq_z he).2
  have hc : cof (arg b) = .big z := by
    rw [arg,cof_app _ (by decide : part bound ≠ z)]; rfl
  have he (x : T) : fs (arg b) x = app b (part (app threshold x)) := by
    rw [arg,fs_app _ (by decide : part bound ≠ z)]; rfl
  have hg : gam z (arg b) n = tower b n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [gam,he,ih]; rfl
  rw [ceiling,fs_psi_diag hn hc (by decide),hg,he]; rfl


theorem ot (s : Base P b) (h : Large P bound) (hl : threshold ≤ b) : isOT (ceiling b) = true := by
  have hh := s.tree.data.2.2.ot
  have ha := isOT_app_of (isOT_arg hh) (by decide : isOT (part bound) = true) (s.ge h)
  have he : bound < arg b := by
    rcases hl.eq_or_lt with rfl|hl
    · exact Tail.mono (by decide)
    exact (app_lt_of_lt hl (fun q hq =>
      (show head (Om one) < part bound by decide).trans_le (s.ge h q hq))).trans_le (le_app_self _ _)
  refine isOT_psi_iff.mpr ⟨rfl,ha,rfl,z_le _,?_⟩
  intro q hq
  rw [arg,comps_app] at hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (comps_lt hh _ hq).trans_le (le_app_self _ _)
  exact ((show ∀ r ∈ comps z (part bound), r ≤ bound by decide) q hq).trans_lt he

theorem limit_kid (hg : Fixed.Large P) (s : Base P b) (h : Large P bound)
    (hl : threshold ≤ b) (hs : standard (put P)) (n : Nat) :
    Tree (expand (put P) n) (tower b n) := by
  induction n with
  | zero =>
    rw [limit_expand s.atomic hs]
    exact Tree.two (Interval.high_step 0)
  | succ n ih =>
    have hh : standard (expand (put P) (n+1)) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    rw [limit_step s.atomic hs] at hh ⊢
    exact Tail.build ih hg s hl (h.mono (Tail.mono (val_lt_Om1 (Tower.val ih))).le) (below _ _) hh

theorem tree (hg : Fixed.Large P) (s : Base P b) (h : Large P bound)
    (hl : threshold ≤ b) (hs : standard (put P)) : Tree (put P) (ceiling b) := by
  have hat : Atomic (put P) := by rw [form];exact (Blocks.large hg shape).atomic
  have hr : Roots (put P) (ceiling b) := s.extend hat hs.1 hs.2 (raw s h hs) (ot s h hl)
  refine .node (tower b) hs.1 hs.2 hr (fun n _ => limit_kid hg s h hl hs n) ?_ ?_
  · intro n _
    cases n with
    | zero => exact z_lt_psi _ _ _
    | succ n =>
      rw [← limit_fs_eq]
      exact (fs_ot_lt hr.ot ⟨isOT_natT n,by rw [limit_cof]; exact ⟨n,rfl⟩⟩).2
  intro y hy hu
  obtain ⟨n,he⟩ := fs_cof_omega _ hr.ot (limit_cof b) _ hy hu
  rw [limit_fs_eq] at he
  exact ⟨n+1,he.le⟩

#print axioms tree
end End
end Quad
end Ytosk.Inverse.Weak
