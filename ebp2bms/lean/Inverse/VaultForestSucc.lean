import Inverse.VaultForestLimit

/-! # At a final 200 the entire horizontal block is copied -/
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

variable (hs : standard (Horizontal.matrix k L)) (ht : Tree M x)
  (hl : 2 ≤ M.length) (he : N = Groups.chain k L ++ liftBy 2 M)
  (hn : standard N) (hu : x ≤ orbit k L n)

theorem sequence (k : Nat) (L : Segment) (y : T) (i : Nat) :
    cof (outer k L (app y one)) = .omega ∧
    fs (outer k L (app y one)) (natT i) =
      psi z (app (headT k L) (mulT (psi (unit L) y z) i)) z := by
  have hh : cof (arg k L (app y one)) = .omega := by
    rw [arg,cof_app _ (by simp)];exact cof_succ_arg _ y
  have hf := omega_psi z hh i
  rw [arg,fs_app _ (by simp),fs_succ_arg] at hf
  exact hf

include d hs ht hl he
theorem expansion (hz : col M (M.length-1) = (0,0,0)) (i : Nat) :
    expand N i = base k ++ row L (expand M 1) i := by
  have hm : M ≠ [] := List.length_pos_iff.mp (by omega)
  have h : M = expand M 1 ++ [(0,0,0)] := by
    have hc : M[M.length-1] = (0,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
  have hh : N = base k ++ (1,1,1)::(pieces L ++ liftBy 2 (expand M 1)) ++ [(2,0,0)] := by
    rw [he,split,Vault.Tags.tile_eq]
    conv_lhs => rw [h]
    simp [lift_shift,TRIO.shiftr01]
  rw [hh,Vault.Tags.repeat_mark (d:=1) (r:=0) _ (floor d hs (ht.child hm 1).1)]
  rfl

include hn hu
theorem succ_step (hz : col M (M.length-1) = (0,0,0)) (i : Nat) :
    evaluate (expand N (i+1)) = fs (evaluate N) (natT (i+1)) := by
  have hm : M ≠ [] := List.length_pos_iff.mp (by omega)
  have hp : expand M 1 ≠ [] := by
    apply List.length_pos_iff.mp
    rw [expand_one,List.length_take];omega
  have ho := valid d ht hu
  rw [insert d hs ht hm he hn ho,Groups.successor ht hm hz]
  rw [Groups.successor ht hm hz] at ho
  have ht' := (ht.child hm 1).1
  have hh := sequence k L (evaluate (expand M 1)) (i+1)
  have h₁ := (Normal.omega_ot ho hh.1 (i+1)).1
  rw [hh.2] at h₁ ⊢
  exact repeated d hs ht' hp (expansion d hs ht hl he hz (i+1))
    ⟨.exp _ hn.1,expand_ne_SRO hn.1 _⟩ (isOT_app_right (isOT_arg (smaller d ht hu hm 1))) h₁

theorem bounds : Remaining.At N := by
  by_cases hz : col M (M.length-1) = (0,0,0)
  · have hm : M ≠ [] := List.length_pos_iff.mp (by omega)
    have hv := insert d hs ht hm he hn (valid d ht hu)
    have hot : isOT (evaluate N) = true := hv.symm ▸ valid d ht hu
    have hc : cof (evaluate N) = .omega := by
      rw [hv,Groups.successor ht hm hz];exact (sequence _ _ _ 0).1
    refine ⟨hot,fun i => ⟨i+2,le_rfl,?_⟩⟩
    rw [succ_step d hs ht hl he hn hu hz (i+1)]
    exact ⟨(Nested.increasing hc).monotone (by omega),(Normal.omega_ot hot hc _).2⟩
  exact limit_bounds d hs ht hl he hn hu hz

#print axioms succ_step
#print axioms bounds
end Projection
end Ytosk.Inverse.Incline
