import Inverse.VaultJointEq

/-! # Horizontal copies and the subscript at their starting point -/
namespace Ytosk.Inverse.Incline
open T Relation Groups Forest
open Third (offset span)
open Layers (start unit start_succ increasing start_zero)
open Principal (standard)
variable {M N : Mat} {k m j q i p t a r : Nat} {L : List (Mat × T)} {ρ : Valn}
open Markers
open Layers (high high_gt high_ot high_fixed)

open Levels (idx)
open Normal (small_node omega_psi)
variable {x y b : T}

open Woods (list mem sorted)

open Vault.Tags (tile tape Segment Child)
variable {P Q R : Mat} {s : Nat}

open BMRank (rank Correct)
open Stack (Tree Roots)
open Googology Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
variable {D E B : trio.State} {n : Nat}

namespace Projection
variable (d : Placed k L)

namespace Joint
variable {σ : Valn}

open Free (strict len)
variable (ht : Tree M x) (ha : Atomic P) (hs : standard N)

def Knows (P : Mat) (L : Segment) (b : T) :=
  ∃ A, Side A P ∧ standard A ∧ (valuation A).v P.length = unit L ∧ initial P A = b

theorem Knows.eq (h : Knows P L b) (g : Side N P) (hs : standard N)
    (hv : (valuation N).v P.length = unit L) : initial P N = b := by
  obtain ⟨A,h,hs',hv',rfl⟩ := h
  exact g.initial_eq h hs hs' (hv.trans hv'.symm)

def active (P : Mat) := isUpg (P ++ [(1,1,1)]) P.length

theorem Side.active_eq (h : Side N P) : isUpg N P.length = active P := by
  apply Bool.eq_iff_iff.mpr
  rw [h.is_upgrade le_rfl,active,isUpg,List.any_eq_true]
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨j,List.mem_range.mpr (by simp;omega),by simp [he]⟩
  rintro ⟨j,hj,he⟩
  have hh : upg (P ++ [(1,1,1)]) j = some P.length := by simpa using he
  have hu := upg_succ_lt hh
  simp at hu
  exact ⟨j,hu,hh⟩

theorem first (h : Side N P) (hs : standard N) : (valuation N).v 0 = z := by
  have hz : col N 0 = (0,0,0) := Principal.head (⟨N,hs⟩ : trio.State)
  rw [((consistent hs.1 hs.2) _ (List.length_pos_iff.mpr h.atom.1)).2,vRhs,e1_of_col hz,if_pos rfl]

include d ht ha hs
theorem side (he : N = P ++ row L M (n+1)) : Side N P := by
  have hc := consistent hs.1 hs.2
  have hp := List.length_pos_iff.mpr ha.1
  have hl : P.length < N.length := by rw [he,row_succ];simp [block,Vault.Tags.tile_eq]
  refine ⟨⟨List.length_pos_iff.mp (by omega),?_⟩,hp,hl,?_,fun _ _ => Free.forward d ht he hc⟩
  · intro i hi hi'
    rcases lt_or_ge i P.length with hj|hj
    · rw [he,← entry_take _ _ hj,List.take_left];exact ha.2 _ hi hj
    exact Free.floor_row d ht he hc hj hi'
  have hh : N = P ++ [(1,1,1)] ++ (pieces L ++ liftBy 2 M ++ row L M n) := by
    rw [he,row_succ,block,Vault.Tags.tile_eq];simp
  rw [hh,show P.length+1 = (P ++ [(1,1,1)]).length by simp,List.take_left]

theorem front (hm : M ≠ []) (he : N = P ++ row L M (n+1))
    (ho : isOT (psi (unit L) x z) = true) : (valuation N).v P.length = unit L := by
  have h := side d ht ha hs he
  rw [row_succ,← List.append_assoc] at he
  exact (single he d ht hm (consistent hs.1 hs.2) h.atom h.pos
    (Principal.head (⟨N,hs⟩ : trio.State)) (first h hs) ho).1

theorem repeated (hm : M ≠ []) (he : N = P ++ row L M (n+1)) (hb : Knows P L b)
    (ho : isOT (psi (unit L) x z) = true)
    (hot : isOT (psi z (app b (mulT (psi (unit L) x z) (n+1))) z) = true) :
    evaluate N = psi z (app b (mulT (psi (unit L) x z) (n+1))) z := by
  have h := side d ht ha hs he
  have hv := hb.eq h hs (front d ht ha hs hm he ho)
  have hr := Projection.read d ht hm he (consistent hs.1 hs.2) h.atom h.pos
    (Principal.head (⟨N,hs⟩ : trio.State)) (first h hs) ho
  apply evaluate_of h.atom hs hot
  rw [← summands_mulT_eq (x:=psi (unit L) x z) ⟨_,_,rfl⟩] at hr
  rw [Snoc.arg,Free.children_split h.take,List.map_append,hr,← hv]
  exact Graft.fold (by rw [show sumN _ = b from hv];exact isOT_arg hot)

theorem value (hm : M ≠ []) (he : N = P ++ block L M) (hb : Knows P L b)
    (ho : isOT (Free.wrap b (unit L) x) = true) : evaluate N = Free.wrap b (unit L) x := by
  have hh : mulT (psi (unit L) x z) 1 = psi (unit L) x z := by simp [mulT]
  have he' : N = P ++ row L M (0+1) := by rw [he,row_succ,show row L M 0 = [] from rfl,List.append_nil]
  have h := repeated d ht ha hs hm he' hb (isOT_app_right (isOT_arg ho)) (by rw [hh];exact ho)
  rw [hh] at h;exact h

#print axioms value
end Joint
end Projection
end Ytosk.Inverse.Incline
