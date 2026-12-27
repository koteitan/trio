import Inverse.VaultFree

/-! # The previous root summands are unchanged at a clean boundary -/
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

namespace Free
open Graft (Boundary)
variable (ht : Tree M x)

def quiet (P : Mat) := upg (P ++ [(1,1,1)]) (P.length-1) = none

theorem children_split (he : N.take P.length = P) :
    children N 0 = children P 0 ++ list N 0 P.length N.length := by
  have hh := children_take N P.length 0
  rw [he] at hh
  rw [hh]
  apply eq_of_sorted_mem _ _ (children_sorted ..)
  · rw [List.pairwise_append]
    refine ⟨(children_sorted ..).filter _,sorted ..,?_⟩
    intro i hi j hj
    exact (of_decide_eq_true (List.mem_filter.mp hi).2 : i < P.length).trans_le (mem.mp hj).2.1
  intro i
  rw [List.mem_append,List.mem_filter,mem,mem_children_iff,decide_eq_true_eq]
  exact ⟨fun h => (lt_or_ge i (P.length)).imp (fun a => ⟨h,a⟩) (fun a => ⟨h,a,h.1⟩),
    fun h => h.elim And.left And.left⟩


theorem start (he : N = P ++ row L M (n+1)) (hq : quiet P) (hp : 0 < P.length) :
    col N P.length = (1,1,1) ∧ upg N (P.length-1) = none := by
  have hh : N = P ++ [(1,1,1)] ++ (pieces L ++ liftBy 2 M ++ row L M n) := by
    rw [he,row_succ,block,Vault.Tags.tile_eq];simp
  have hl : P.length-1+1 < (P ++ [(1,1,1)]).length := by simp;omega
  rw [← upg_take N hl,hh,List.take_left,List.append_assoc]
  exact ⟨Blocks.col_right P _ 0,hq⟩

include d ht
theorem edge (he : N = P ++ row L M (n+1)) (hq : quiet P) (ha : Atomic P) (hc : Cons N ρ) :
    Atomic N ∧ Boundary N P.length := by
  have hp := List.length_pos_iff.mpr ha.1
  have hl : P.length ≤ N.length := by rw [he,List.length_append];omega
  have hh := start he hq hp
  have hat : Atomic N := by
    refine ⟨List.length_pos_iff.mp (by omega),?_⟩
    intro i hi hi'
    rcases lt_or_ge i P.length with hj|hj
    · rw [he,← entry_take _ _ hj,List.take_left];exact ha.2 _ hi hj
    exact floor_row d ht he hc hj hi'
  refine ⟨hat,hp,hl,hh.2,fun j c hj hl hu => (forward d ht he hc hj hl hu).le,?_⟩
  intro j i hj hl' he'
  obtain ⟨hu,hv,hw⟩ := (par0_spec _).mp he'
  by_cases hi : 0 < i
  · right
    by_contra! hi'
    have := hat.2 i hi (by omega)
    have hb := e0_of_col hh.1
    rcases hj.eq_or_lt with rfl|hj
    · omega
    have := hw _ hi' hj;omega
  exact .inl (by omega)

#print axioms edge
omit ht in
theorem no_upgrade (he : N = P ++ row L [] n) (hq : quiet P) (hc : Cons N ρ) (hp : 0 < P.length)
    (hi : P.length ≤ i) (hl : i < N.length) (ha : par N 1 i = some 0) :
    isUpg N i ≠ true := by
  have hh : row L [] n = tape (List.replicate n L) := by
    clear he
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [row_succ,List.replicate_succ,Vault.Tags.cons,ih,block,Woods.lift_nil,List.append_nil]
  have hd : Horizontal.Valid k (List.replicate n L) := fun _ hm => (List.eq_of_mem_replicate hm).symm ▸ d
  rw [ne_eq,isUpg,List.any_eq_true]
  rintro ⟨j,hj,hu⟩
  have hj' := List.mem_range.mp hj
  have hu' : upg N j = some i := by simpa using hu
  obtain ⟨m,hm,hp',_,hs⟩ := upg_spec hu'
  rw [ha] at hp';cases hp'
  rcases lt_or_ge j P.length with hx|hx
  · have ha' : j = P.length-1 := by rcases hs with e|⟨_,e⟩ <;> omega
    obtain _|n := n
    · rw [he,show row L [] 0 = [] from rfl,List.append_nil] at hl;omega
    rw [ha',(start he hq hp).2] at hu';contradiction
  rw [hh] at he
  exact (upg_e12 hu').2 ((Horizontal.plain he hd hc hx hj').2 hm)

end Free
end Projection
end Ytosk.Inverse.Incline
