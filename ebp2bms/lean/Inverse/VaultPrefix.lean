import Ytosk.V3S1T1
import Inverse.VaultCheck

/-! # Replaying the same endpoint over every atomic prefix admitting 111 -/
namespace Ytosk.Inverse.Vault.Replay
open T Forest Graft Levels
open Principal (standard)
open Markers (A)
open Stack (Tree Roots)
variable {P M N : Mat} {k i : Nat} {x y b : T}

open BMRank (rank Correct)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {D E : trio.State} {a : exbOT.State}
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

open scoped Classical
theorem at_head (ha : Atomic P) (hm : P.take 3 = Mlen 3)
    (hs : standard (P ++ [(1,1,1)])) : standard (P ++ headM) := by
  have hl : 2 < P.length := by
    have he := congrArg List.length hm
    rw [List.length_take,Mlen_length] at he;omega
  have hf : col P 1 = (1,1,1) := by rw [← col_take _ (by decide : 1 < 3),hm];rfl
  let N := P ++ [(1,1,1)]
  have hz : col N 0 = (0,0,0) := Principal.head (⟨N,hs⟩ : trio.State)
  have hv : col N P.length = (1,1,1) := Blocks.col_right P [(1,1,1)] 0
  have h1 : col N 1 = (1,1,1) := by rw [← col_take _ (by omega : 1 < P.length),show N.take P.length = P from List.take_left,hf]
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
  have he : Sibling.Copy N P 0 1 1 := Sibling.copy (Sibling.row _ _) hh (by decide)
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
  have ht : standard (expand N 2) := ⟨.exp 2 hs.1,expand_ne_SRO hs.1 _⟩
  have h2 : col N 2 = (2,1,1) := by
    rw [← col_take _ hl,show N.take P.length = P from List.take_left,← col_take _ (by decide : 2 < 3),hm];rfl
  have hv' : TRIO.le1 N 0 2 := by
    have hb : 2 < N.length := by simp [N];omega
    refine ⟨by omega,hb,.single ((par1_iff _ hb).mp ?_)⟩
    have hy : par N 0 2 = some 1 := by
      rw [par0_spec,e0_of_col h1,e0_of_col h2]
      exact ⟨by decide,by decide,fun j hj hj' => by omega⟩
    have hx : par N 0 1 = some 0 := by
      rw [par0_spec,e0_of_col hz,e0_of_col h1]
      exact ⟨by decide,by decide,fun j hj hj' => by omega⟩
    rw [par,hy,climb,if_neg (by rw [e1_of_col h1,e1_of_col h2];decide),
      hx,climb,if_pos (by rw [e1_of_col hz,e1_of_col h2];decide)]
  obtain ⟨hl',hc'⟩ := he.after (by omega : 2 < P.length-0)
  rw [if_pos hv',e0_of_col h2,e1_of_col h2,e2_of_col h2] at hc'
  have hh := (Sibling.extend ht (Sibling.extend ht (he.first hs hz).1 hh' hc).1 hl' hc').2
  rw [List.append_assoc,List.append_assoc] at hh
  exact hh


theorem at_middle (ha : Atomic P) (he : P.take 3 = Mlen 3) (hs : standard (P ++ baseM ++ [(3,1,0)])) :
    standard (P ++ baseM ++ payload) := by
  let R := P ++ baseM
  let N := cap R 3
  have hi : SInvX N := (sInvX_std' hs.1).resolve_left hs.2
  have hc : col N R.length = (3,1,0) := Blocks.col_right _ [(3,1,0)] 0
  obtain ⟨q,hq⟩ := par1_exists hi.e00 hi.r01 (by rw [e1_of_col hc];decide : 0 < entry N 1 R.length)
  have hlow := pred_level hi hq
  rw [e1_of_col hc] at hlow
  have hx := par_lt _ _ _ _ hq
  have hz : q = 0 := by
    rw [← entry_take _ _ hx,show N.take R.length = R from List.take_left] at hlow
    by_cases hl : q < P.length
    · have hl' : P.length < R.length := by simp [R,baseM]
      have hh := anc0_between (anc0_of_par _ _ _ _ hq) P.length hl hl'.le
      rw [← entry_take _ _ hx,← entry_take N 0 hl',show N.take R.length = R from List.take_left,
        e0_of_col (show col R P.length = (1,1,0) from Blocks.col_right _ baseM 0),
        ← entry_take R 0 hl, show R.take P.length = P from List.take_left] at hh
      by_contra! hn
      exact (ha.2 _ (Nat.pos_of_ne_zero hn) hl).not_ge (Nat.le_of_lt_succ hh)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hl)
    change P.length+i < (P++baseM).length at hx
    rw [List.length_append,show baseM.length = 3 from rfl] at hx
    have he : col R (P.length+i) = col baseM i := Blocks.col_right _ _ i
    rw [e1_of_col he] at hlow
    have h3 : i < 3 := by omega
    interval_cases i <;> contradiction
  subst q
  have ht : standard (expand N 2) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
  have h1 : expand N 1 = R := by rw [expand_one];simp [N,cap]
  rw [Pier.cap_step hq hs 1,h1] at ht
  obtain ⟨L,hL⟩ : ∃ L, R = Mlen 3 ++ L := by
    refine ⟨P.drop 3 ++ baseM,?_⟩
    rw [← he,← List.append_assoc,List.take_append_drop]
  have hh : Groups.liftBy 3 R = payload ++ Groups.liftBy 3 L := by
    rw [hL,Groups.lift_shift,Groups.lift_shift,TRIO.shiftr01,List.map_append];rfl
  rw [hh,← List.append_assoc] at ht
  have hf := Sibling.take (i:=(R++payload).length) ht
  rw [List.take_left] at hf
  exact hf


theorem at_prefix (ha : Atomic P) (hm : P.take 3 = Mlen 3) (hs : standard (P ++ [(1,1,1)])) :
    standard (P ++ Peak.tailM) := Peak.end_path (at_middle ha hm (first_leg (at_head ha hm hs)))

#print axioms at_prefix
end Ytosk.Inverse.Vault.Replay
