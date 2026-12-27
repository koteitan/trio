import Inverse.VaultForestRow

/-! # Fundamental sequences when the projected matrix ends in a limit -/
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

include d ht hu
theorem valid : isOT (outer k L x) = true :=
  valid_outer d ht.data.2.2.ot (val_lt_Om1 (Tower.val ht)) (growth d hu)

theorem smaller (hm : M ≠ []) (i : Nat) : isOT (outer k L (evaluate (expand M i))) = true :=
  valid d (ht.child hm i).1 ((ht.child hm i).2.le.trans hu)

include hs he hn hl
theorem limit_step (hz : col M (M.length-1) ≠ (0,0,0)) (i : Nat) :
    evaluate (expand N (i+1)) = outer k L (evaluate (expand M (i+1))) := by
  have hm : M ≠ [] := List.length_pos_iff.mp (by omega)
  have hh : expand N (i+1) = Groups.chain k L ++ liftBy 2 (expand M (i+1)) := by
    rw [he]
    exact (Woods.move 1 _ (M:=M) (Peel.move ht.cut.last hm hz) _).2
  apply insert d hs (ht.child hm (i+1)).1 _ hh ⟨.exp _ hn.1,expand_ne_SRO hn.1 _⟩ (smaller d ht hu hm _)
  intro h
  have hv := (Woods.tree_lt (D:=trio.step ht.cut.last i) (E:=trio.step ht.cut.last (i+1))
    (ht.child hm i).1 (ht.child hm (i+1)).1).mp (Groups.strict_steps hm hz i)
  rw [h] at hv;exact not_lt_z _ hv

theorem limit_bounds (hz : col M (M.length-1) ≠ (0,0,0)) : Remaining.At N := by
  have hm : M ≠ [] := List.length_pos_iff.mp (by omega)
  have hb : Remaining.At M := Stack.bounds ht.cut (A:=ht.cut.last) .refl hm
  have hc := (Tower.limit_cof ht hm hz).2
  have ho := valid d ht hu
  rw [Remaining.At,insert d hs ht hm he hn ho]
  refine ⟨ho,fun i => ?_⟩
  obtain ⟨j,hj,h₁,h₂⟩ := hb.2 i
  rw [ht.eval] at h₁ h₂
  refine ⟨j,hj,?_⟩
  obtain _|j := j
  · omega
  rw [limit_step d hs ht hl he hn hu hz]
  have hh : cof (arg k L x) = .omega := by
    rw [arg,cof_app _ (by simp)];exact (omega_psi _ hc 0).1
  rw [outer,(omega_psi z hh i).2,arg,fs_app _ (by simp),(omega_psi (unit L) hc i).2]
  exact ⟨(mono k L).monotone h₁,mono k L h₂⟩

#print axioms limit_step
#print axioms limit_bounds
end Projection
end Ytosk.Inverse.Incline
