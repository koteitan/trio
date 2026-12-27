import Inverse.VaultFreeOT

/-! # Fundamental sequences below a 111 following an arbitrary quiet prefix -/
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

variable (hq : quiet P) (ha : Atomic P) (hm : M ≠ [])
  (he : N = P ++ block L M) (hn : standard N)
  (hs : isOT (wrap (Snoc.arg P) (unit L) z) = true)
  (ho : isOT (wrap (Snoc.arg P) (unit L) x) = true)

theorem floor_all (h : Sound L) : Badge.Floor 2 (pieces L) := by
  induction L with
  | nil => intro i hi;contradiction
  | cons p L ih =>
    rw [pieces,List.flatMap_cons]
    refine Canopy.floor_app (A:=piece p.1) ?_ (ih (fun q hq => h q (by simp [hq])))
    rintro (_|i) hi
    · exact le_rfl
    have hh : Badge.Floor 3 (liftBy 3 p.1) := (Deep.ground (h p List.mem_cons_self) 3).shape.lower
    rw [lift_shift] at hh
    exact (by decide : 2 ≤ 3).trans (hh (i:=i) (Nat.lt_of_succ_lt_succ hi))

theorem sequence (b u y : T) (i : Nat) :
    cof (wrap b u (app y one)) = .omega ∧
    fs (wrap b u (app y one)) (natT i) =
      psi z (app b (mulT (psi u y z) i)) z := by
  have hh : cof (app b (psi u (app y one) z)) = .omega := by
    rw [cof_app _ (by simp)];exact cof_succ_arg _ y
  have hf := omega_psi z hh i
  rw [fs_app _ (by simp),fs_succ_arg] at hf
  exact hf

include d ht he hm
theorem expansion (hz : col M (M.length-1) = (0,0,0)) (i : Nat) :
    expand N i = P ++ row L (expand M 1) i := by
  have h : M = expand M 1 ++ [(0,0,0)] := by
    have := List.length_pos_iff.mpr hm
    have hc : M[M.length-1] = (0,0,0) := by
      simpa [col,List.getD_eq_getElem?_getD,show M.length-1 < M.length by omega] using hz
    rw [expand_one,← hc,List.take_append_getElem,show M.length-1+1 = M.length by omega,List.take_length]
  have hh : N = P ++ (1,1,1)::(pieces L ++ liftBy 2 (expand M 1)) ++ [(2,0,0)] := by
    rw [he,block,Vault.Tags.tile_eq]
    conv_lhs => rw [h]
    simp [lift_shift,TRIO.shiftr01]
  have hf : Badge.Floor 2 (pieces L ++ liftBy 2 (expand M 1)) :=
    Canopy.floor_app (floor_all d.1) (Deep.ground (ht.child hm 1).1 2).shape.lower
  rw [hh,Vault.Tags.repeat_mark (d:=1) (r:=0) _ hf];rfl

include hq ha hn ho
omit hm in
theorem value : evaluate N = wrap (Snoc.arg P) (unit L) x := by
  have hh : mulT (psi (unit L) x z) 1 = psi (unit L) x z := by simp [mulT]
  have he' : N = P ++ row L M (0+1) := by rw [he,row_succ,show row L M 0 = [] from rfl,List.append_nil]
  have h := read d ht he' hq ha hn (isOT_app_right (isOT_arg ho)) (by rw [hh];exact ho)
  rw [hh] at h;exact h

include hs
omit he hn hq ha in
theorem smaller (i : Nat) :
    isOT (wrap (Snoc.arg P) (unit L) (evaluate (expand M i))) = true :=
  valid (d.arg_small.1.outer d.arg_small.2).pos.le hs ho (val_lt_Om1 (Tower.val ht))
    (ht.child hm i).1.data.2.2.ot (ht.child hm i).2.le

theorem succ_step (hz : col M (M.length-1) = (0,0,0)) (i : Nat) :
    evaluate (expand N (i+1)) = fs (evaluate N) (natT (i+1)) := by
  rw [value d ht hq ha he hn ho,Groups.successor ht hm hz]
  have ho' := ho
  rw [Groups.successor ht hm hz] at ho'
  have hh := sequence (Snoc.arg P) (unit L) (evaluate (expand M 1)) (i+1)
  have h₁ := (Normal.omega_ot ho' hh.1 (i+1)).1
  rw [hh.2] at h₁ ⊢
  exact read d (ht.child hm 1).1 (expansion d ht hm he hz (i+1)) hq ha
    ⟨.exp _ hn.1,expand_ne_SRO hn.1 _⟩ (isOT_app_right (isOT_arg (smaller d ht hm hs ho 1))) h₁

theorem limit_step (hz : col M (M.length-1) ≠ (0,0,0)) (i : Nat) :
    evaluate (expand N i) = wrap (Snoc.arg P) (unit L) (evaluate (expand M i)) := by
  have hh : expand N i = P ++ block L (expand M i) := by
    rw [he,block,block,← List.append_assoc,← List.append_assoc]
    exact (Woods.move 1 _ (M:=M) (Peel.move ht.cut.last hm hz) _).2
  exact value d (ht.child hm i).1 hq ha hh ⟨.exp _ hn.1,expand_ne_SRO hn.1 _⟩ (smaller d ht hm hs ho _)

theorem bounds : Remaining.At N := by
  have hv := value d ht hq ha he hn ho
  rw [Remaining.At,hv]
  refine ⟨ho,fun i => ?_⟩
  by_cases hz : col M (M.length-1) = (0,0,0)
  · have hc : cof (wrap (Snoc.arg P) (unit L) x) = .omega := by
      rw [Groups.successor ht hm hz];exact (sequence _ _ _ 0).1
    refine ⟨i+2,le_rfl,?_⟩
    rw [succ_step d ht hq ha hm he hn hs ho hz (i+1),hv]
    exact ⟨(Nested.increasing hc).monotone (by omega),(Normal.omega_ot ho hc _).2⟩
  have hb : Remaining.At M := Stack.bounds ht.cut (A:=ht.cut.last) .refl hm
  have hc := (Tower.limit_cof ht hm hz).2
  obtain ⟨j,hj,h₁,h₂⟩ := hb.2 i
  rw [ht.eval] at h₁ h₂
  refine ⟨j,hj,?_⟩
  rw [limit_step d ht hq ha hm he hn hs ho hz]
  have hh : cof (app (Snoc.arg P) (psi (unit L) x z)) = .omega := by
    rw [cof_app _ (by simp)];exact (omega_psi _ hc 0).1
  rw [wrap,(omega_psi z hh i).2,fs_app _ (by simp),(omega_psi (unit L) hc i).2]
  exact ⟨(strict _ _).monotone h₁,strict _ _ h₂⟩

#print axioms bounds
#print axioms succ_step
#print axioms limit_step
end Free
end Projection
end Ytosk.Inverse.Incline
