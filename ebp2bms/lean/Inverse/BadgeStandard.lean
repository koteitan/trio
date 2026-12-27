import Inverse.BadgeCut
/-! # The first marked diagonal is standard above every prefix used in the gap reduction -/
namespace Ytosk.Inverse.Badge
open T Levels Forest Graft Relation
open Groups (liftBy lift_shift)
open Stack (Tree Roots)
open Principal (standard)
open BMRank (rank)
open Normal (Body Piece block empty_tree many)
variable {F : T → T} {a x y v b w u t : T} {r k d e i n s : Nat} {A B C L R M N P : Mat} {D E : trio.State}
open Normal (omega_psi omega_ot)
open Scheme (Solved Induct solved_seq moving_solved solve_cap)

open Sibling (Copy copy row)
open Witness (highM)
abbrev base (P : Mat) := P ++ pair 1
variable {c : Nat × Nat × Nat}

theorem lift_three (ha : Atomic P) (hl : 1 < P.length) (hf : col P 1 = (1,1,1))
    (hs : standard (P ++ [(1,1,1)])) (hl2 : 2 < P.length) (hf2 : col P 2 = (2,1,1)) :
    standard (base P ++ [(3,2,1)]) := by
  let N := P ++ [(1,1,1)]
  have hz : col N 0 = (0,0,0) := Principal.head (⟨N,hs⟩ : trio.State)
  have hv : col N P.length = (1,1,1) := Blocks.col_right P [(1,1,1)] 0
  have h1 : col N 1 = (1,1,1) := by rw [← col_take _ hl,show N.take P.length = P from List.take_left,hf]
  have hp : par N 0 P.length = some 0 := by
    rw [par0_spec,e0_of_col hv,e0_of_col hz]
    refine ⟨by omega,by decide,?_⟩
    intro j hj hj'
    rw [← entry_take _ _ hj',show N.take P.length = P from List.take_left]
    exact ha.2 _ hj hj'
  have hp' : par N 1 P.length = some 0 := by
    rw [par,hp,climb,if_pos (by rw [e1_of_col hz,e1_of_col hv]; decide)]
  have hh : par N 2 P.length = some 0 := by
    rw [par,hp',climb,if_pos (by rw [e2_of_col hz,e2_of_col hv]; decide)]
  have he : Copy N P 0 1 1 := copy (row _ _) hh (by decide)
    (by rw [e0_of_col hz]; rfl) (by rw [e1_of_col hz]; rfl)
  obtain ⟨hh',hc⟩ := he.after (by omega : 1 < P.length-0)
  have hu : TRIO.le1 N 0 1 := by
    have hb : 1 < N.length := by simp [N]; omega
    refine ⟨by omega,hb,.single ((par1_iff _ hb).mp ?_)⟩
    have hy : par N 0 1 = some 0 := by
      rw [par0_spec,e0_of_col hz,e0_of_col h1]
      exact ⟨by decide,by decide,fun j hj hj' => by omega⟩
    rw [par,hy,climb,if_pos (by rw [e1_of_col hz,e1_of_col h1]; decide)]
  rw [if_pos hu,e0_of_col h1,e1_of_col h1,e2_of_col h1] at hc
  have hp := (Sibling.extend ⟨.exp 2 hs.1,expand_ne_SRO hs.1 _⟩ (he.first hs hz).1 hh' hc).1
  obtain ⟨hh2,hc2⟩ := he.after (by omega : 2 < P.length-0)
  have h2 : col N 2 = (2,1,1) := by rw [← col_take _ hl2,show N.take P.length = P from List.take_left,hf2]
  have hu' : TRIO.le1 N 0 2 := by
    have hb : 2 < N.length := by simp [N]; omega
    refine ⟨by omega,hb,.single ((par1_iff _ hb).mp ?_)⟩
    have hy : par N 0 2 = some 1 := by
      rw [par0_spec,e0_of_col h1,e0_of_col h2]
      exact ⟨by decide,by decide,fun j hj hj' => by omega⟩
    have hx : par N 0 1 = some 0 := by
      rw [par0_spec,e0_of_col hz,e0_of_col h1]
      exact ⟨by decide,by decide,fun j hj hj' => by omega⟩
    rw [par,hy,climb,if_neg (by rw [e1_of_col h1,e1_of_col h2];decide),hx,climb,
      if_pos (by rw [e1_of_col hz,e1_of_col h2]; decide)]
  rw [if_pos hu',e0_of_col h2,e1_of_col h2,e2_of_col h2] at hc2
  have hh3 := (Sibling.extend ⟨.exp 2 hs.1,expand_ne_SRO hs.1 _⟩ hp hh2 hc2).2
  simpa [base,pair,marked] using hh3


def ext (P : Mat) (c : Nat × Nat × Nat) := base P ++ [c]

theorem pair_cols (P : Mat) (c : Nat × Nat × Nat) :
    col (ext P c) P.length = (1,1,0) ∧ col (ext P c) (P.length+1) = (2,2,1) ∧
    col (ext P c) (base P).length = c := by
  refine ⟨?_,?_,Blocks.col_right _ [c] 0⟩
  · rw [ext,base,List.append_assoc];exact Blocks.col_right P (pair 1 ++ [c]) 0
  rw [ext,base,List.append_assoc];exact Blocks.col_right P (pair 1 ++ [c]) 1

theorem len (P : Mat) : (base P).length = P.length+2 := by simp [base,pair,marked]

theorem after_three (hc : c.1 = 3) :
    par (ext P c) 0 (base P).length = some (P.length+1) := by
  obtain ⟨_,hb,he⟩ := pair_cols P c
  rw [par0_spec,e0_of_col hb,e0_of_col he,hc,len]
  exact ⟨by omega,by decide,by intro i hi hi';omega⟩

theorem after_two (hc : c.1 = 2) :
    par (ext P c) 0 (base P).length = some P.length := by
  obtain ⟨ha,hb,he⟩ := pair_cols P c
  rw [par0_spec,e0_of_col ha,e0_of_col he,hc,len]
  refine ⟨by omega,by decide,?_⟩
  intro i hi hi'
  rw [show i = P.length+1 by omega,e0_of_col hb]

theorem parent (P : Mat) (c : Nat × Nat × Nat) :
    par (ext P c) 0 (P.length+1) = some P.length := by
  obtain ⟨ha,hb,_⟩ := pair_cols P c
  rw [par0_spec,e0_of_col ha,e0_of_col hb]
  exact ⟨by omega,by decide,by intro i hi hi';omega⟩

theorem high_parent (hc : c.1 = 3) (hd : c.2.1 = 2) :
    par (ext P c) 1 (base P).length = some P.length := by
  obtain ⟨ha,hb,he⟩ := pair_cols P c
  rw [len] at he
  rw [par,after_three hc,len,climb,if_neg (by rw [e1_of_col hb,e1_of_col he,hd];decide),
    parent,climb,if_pos (by rw [e1_of_col ha,e1_of_col he,hd];decide)]

theorem upper (hs : standard (ext P (3,2,1))) : standard (ext P (3,2,0)) := by
  obtain ⟨ha,hb,he⟩ := pair_cols P (3,2,1)
  have hp : par (ext P (3,2,1)) 2 (base P).length = some P.length := by
    rw [len] at he
    rw [par,high_parent rfl rfl,len,climb,if_pos (by rw [e2_of_col ha,e2_of_col he];decide)]
  unfold ext at ha
  have hh : Copy (ext P (3,2,1)) (base P) P.length 2 1 :=
    copy (row _ _) hp (by decide) (by rw [e0_of_col ha];rfl) (by rw [e1_of_col ha];rfl)
  exact (hh.first hs ha).2

theorem middle (hs : standard (ext P (3,2,0))) : standard (ext P (3,1,0)) := by
  obtain ⟨ha,_,_⟩ := pair_cols P (3,2,0)
  unfold ext at ha
  have hh : Copy (ext P (3,2,0)) (base P) P.length 2 0 :=
    copy (row _ _) (high_parent rfl rfl) (by decide) (by rw [e0_of_col ha];rfl) rfl
  exact (hh.first hs ha).2


theorem lower (h : Gaps.High P) (hs : standard (ext P (3,1,0))) :
    standard (ext P (3,0,0)) := by
  let N := ext P (3,1,0)
  obtain ⟨ha,hb,he⟩ := pair_cols P (3,1,0)
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hx : N.take P.length = P := by simp [N,ext,base,List.append_assoc]
  have hp : par N 0 P.length = some 0 :=
    (Seat.start hi h.base.seed.atomic hx).parent (e0_of_col ha)
  have hu : par (ext P (3,1,0)) 1 (base P).length = some 0 := by
    rw [len] at he
    change par (ext P (3,1,0)) 0 _ = _ at hp
    rw [par,after_three rfl,len,climb,if_neg (by rw [e1_of_col hb,e1_of_col he];decide),
      parent,climb,if_neg (by rw [e1_of_col ha,e1_of_col he];decide),hp]
    have := h.size
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P.length ≠ 0)
    rw [hj] at he ⊢
    rw [climb,if_pos (by rw [hi.r01 _ hi.e00,e1_of_col he];decide)]
  have hz : col (base P ++ [(3,1,0)]) 0 = (0,0,0) := Principal.head (⟨_,hs⟩ : trio.State)
  have hh : Copy (ext P (3,1,0)) (base P) 0 3 0 :=
    copy (row _ _) hu (by decide) (by rw [e0_of_col hz];rfl) rfl
  exact (hh.first hs hz).2

theorem low (hs : standard (ext P (3,0,0))) : standard (ext P (2,2,1)) := by
  have hh : Copy (ext P (3,0,0)) (base P) (P.length+1) 0 0 :=
    copy (row _ _) (after_three rfl) (by decide) rfl rfl
  exact (hh.first hs (pair_cols P _).2.1).2

theorem last (hs : standard (ext P (2,2,1))) : standard (limit P) := by
  obtain ⟨ha,_,he⟩ := pair_cols P (2,2,1)
  have hp : par (ext P (2,2,1)) 2 (base P).length = some P.length := by
    rw [len] at he
    rw [par,par,after_two rfl,len,climb,if_pos (by rw [e1_of_col ha,e1_of_col he];decide),
      climb,if_pos (by rw [e2_of_col ha,e2_of_col he];decide)]
  unfold ext at ha
  have hh : Copy (ext P (2,2,1)) (base P) P.length 1 1 :=
    copy (row _ _) hp (by decide) (by rw [e0_of_col ha];rfl) (by rw [e1_of_col ha];rfl)
  exact (hh.first hs ha).2

def Prefix (P : Mat) := P = highM.1 ∨ 2 < P.length ∧ col P 2 = (2,1,1)

theorem limit_std (h : Gaps.High P) (hp : Prefix P) : standard (limit P) := by
  rcases hp with rfl|⟨hl,hf⟩
  · exact short
  exact last (low (lower h (middle (upper
    (lift_three h.base.seed.atomic h.size h.front h.ext hl hf)))))

#print axioms limit_std
end Ytosk.Inverse.Badge
