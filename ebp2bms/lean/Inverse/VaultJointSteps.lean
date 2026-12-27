import Inverse.VaultJointBlank

/-! # A final forest at a tag carrying an incoming upgrade -/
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

variable (hm : M ≠ []) (he : N = P ++ block L M) (hu : active P = true)
  (hb : Knows P L b) (hz : isOT (Free.wrap b (unit L) z) = true)
  (ho : isOT (Free.wrap b (unit L) x) = true)
include d ht hm hz ho

theorem smaller (i : Nat) :
    isOT (Free.wrap b (unit L) (evaluate (expand M i))) = true :=
  Free.valid (d.arg_small.1.outer d.arg_small.2).pos.le hz ho (val_lt_Om1 (Tower.val ht))
    (ht.child hm i).1.data.2.2.ot (ht.child hm i).2.le

include ha hs he hb
theorem limit_step (h : col M (M.length-1) ≠ (0,0,0)) (i : Nat) :
    evaluate (expand N (i+1)) = Free.wrap b (unit L) (evaluate (expand M (i+1))) := by
  have hh : expand N (i+1) = P ++ block L (expand M (i+1)) := by
    rw [he,block,block,← List.append_assoc,← List.append_assoc]
    exact (Woods.move 1 _ (M:=M) (Peel.move ht.cut.last hm h) _).2
  apply value d (ht.child hm (i+1)).1 ha ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩ _ hh hb (smaller d ht hm hz ho _)
  intro hn
  have hv := (Woods.tree_lt (D:=trio.step ht.cut.last i) (E:=trio.step ht.cut.last (i+1))
    (ht.child hm i).1 (ht.child hm (i+1)).1).mp (Groups.strict_steps hm h i)
  rw [hn] at hv;exact not_lt_z _ hv

include hu
theorem succ_step (h : col M (M.length-1) = (0,0,0)) (i : Nat) :
    evaluate (expand N (i+1)) =
    fs (evaluate N) (natT (if expand M 1 = [] then i else i+1)) := by
  rw [value d ht ha hs hm he hb ho,Groups.successor ht hm h]
  have h₀ := ho
  rw [Groups.successor ht hm h] at h₀
  have ht' := (ht.child hm 1).1
  have hr := Free.expansion d ht hm he h (i+1)
  have hn : standard (expand N (i+1)) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  have hv (j : Nat) := Free.sequence b (unit L) (evaluate (expand M 1)) j
  have h₁ (j : Nat) : isOT (psi z (app b (mulT (psi (unit L) (evaluate (expand M 1)) z) j)) z) = true := by
    rw [← (hv j).2];exact (Normal.omega_ot h₀ (hv j).1 j).1
  rw [(hv _).2]
  split
  · rename_i hh
    have h₂ := h₁ i
    rw [hh] at hr h₂ ⊢
    exact read_blank d ha hn hr hu hb h₂
  rename_i hh
  exact repeated d ht' ha hn hh hr hb (isOT_app_right (isOT_arg (smaller d ht hm hz ho 1))) (h₁ _)

theorem bounds : Remaining.At N := by
  have hval := value d ht ha hs hm he hb ho
  rw [Remaining.At,hval]
  refine ⟨ho,fun i => ?_⟩
  by_cases h : col M (M.length-1) = (0,0,0)
  · have hc : cof (Free.wrap b (unit L) x) = .omega := by
      rw [Groups.successor ht hm h];exact (Free.sequence _ _ _ 0).1
    refine ⟨i+2,le_rfl,?_⟩
    rw [succ_step d ht ha hs hm he hu hb hz ho h (i+1),hval]
    exact ⟨(Nested.increasing hc).monotone (by split <;> omega),(Normal.omega_ot ho hc _).2⟩
  have hf : Remaining.At M := Stack.bounds ht.cut (A:=ht.cut.last) .refl hm
  have hc := (Tower.limit_cof ht hm h).2
  obtain ⟨j,hj,h₁,h₂⟩ := hf.2 i
  rw [ht.eval] at h₁ h₂
  obtain _|j := j
  · omega
  refine ⟨j+1,hj,?_⟩
  rw [limit_step d ht ha hs hm he hb hz ho h]
  have hh : cof (app b (psi (unit L) x z)) = .omega := by
    rw [cof_app _ (by simp)];exact (omega_psi _ hc 0).1
  rw [Free.wrap,(omega_psi z hh i).2,fs_app _ (by simp),(omega_psi (unit L) hc i).2]
  exact ⟨(strict _ _).monotone h₁,strict _ _ h₂⟩

#print axioms succ_step
#print axioms bounds
end Joint
end Projection
end Ytosk.Inverse.Incline
