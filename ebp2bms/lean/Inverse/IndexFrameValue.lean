import Inverse.IndexSpurValue

/-! # Reading the final column while its first two entries decrease -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

variable {q r t k m l : Nat} {x y : T}


theorem advance_history (u : Layer M 0 p j L ρ) (hc : Cons M ρ)
    (hv : ρ.v p = a) (ha : isOT a = true) (hd : Placed 0 L)
    (hi : p+Layers.size 0 L < M.length) (old : History M ρ p a) :
    History M ρ (p+Layers.size 0 L) (add a (unit L)) := by
  have hp := (u.parent_last (by unfold Layers.size; omega) hi).mpr (e0_of_col (u.edge hi))
  have hq : par M 0 (offset p 0) = some p := (mem_children_iff.mp
    (by rw [u.roots];simp : offset p 0 ∈ children M p)).2
  intro t ht
  rw [ancL_eq hp,ancL_eq hq] at ht
  rcases List.mem_cons.mp ht with rfl|ht
  · rw [marker u hc hv ha hd];exact ⟨isOT_add ha (single hd).1,le_rfl⟩
  rcases List.mem_cons.mp ht with rfl|ht
  · rw [hv];exact ⟨ha,(unit_gt hd a).le⟩
  exact ⟨(old t ht).1,(old t ht).2.trans (unit_gt hd a).le⟩

theorem Frame.lt (h : Frame N j a s d k Q) : a < s := by
  induction h with
  | last _ _ hd => exact unit_gt hd _
  | cons hd _ ih => exact (unit_gt hd _).trans ih

theorem Frame.shape (h : Frame N j a s d k Q) (n i l : Nat) :
    Shape (N ++ suffixAt d k n i l) (j*2) j := by
  induction h with
  | @last L j a hd =>
    have hh := (alone hd j a).toShape
    refine ⟨by simp [suffixAt];omega,rfl,⟨1,by rw [part_eq];rfl⟩,?_⟩
    intro t ht hl
    by_cases hv : t < (block j L).length
    · rw [← entry_take _ _ hv,List.take_left];exact hh.rest _ ht hv
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hv)
    rw [Blocks.ent_right,suffixAt]
    by_cases hn : t < (rail (j*2+2) (j+1) (n+1)).length
    · rw [← entry_take _ _ hn,List.take_left];exact (greater hn)
    rw [List.length_append,suffixAt,List.length_append,List.length_singleton] at hl
    rw [show t = (rail (j*2+2) (j+1) (n+1)).length+0 by omega,Blocks.ent_right]
    change j*2+1 < j*2+2+i;omega
  | cons _ _ ih => rw [List.append_assoc];exact shape_block (.inr ih)

theorem Frame.rung (h : Frame N j a s d k Q) (hi : i ≤ n+1) (hl : l ≤ k)
    (he : M = P ++ (N ++ suffixAt d k n i l)) (hc : Cons M ρ) (hv : ρ.v P.length = a)
    (ha : isOT a = true) (old : History M ρ P.length a)
    (hs : isOT (F 0 s) = true) (hs' : s < E0) (hg : ∀ m, Gap s (tower s z (m+1))) :
    ∃ x, Below s x ∧ ρ.o P.length = psi a (psi s (tower s (tipArg s x (n+1-i)) i) z) z := by
  induction h generalizing P with
  | last j a hd =>
    rw [← List.append_assoc] at he
    have hh := spur he hi hl hd hc
    obtain ⟨ho,ht⟩ := hh.tip_sub hc hv ha old hd
    have hx : Below _ _ := ⟨hs,hs',hg,ho,ht⟩
    exact ⟨_,hx,hh.value hc hv ha hd rfl hx rfl⟩
  | @cons N Q j d k L a s hd h ih =>
    rw [List.append_assoc,← List.append_assoc] at he
    have hh := layer he (.inr (.inl (h.shape _ _ _))) hd.1 hc
    have ht : (P ++ block j L).length = P.length + Layers.size 0 L := by simp [block_len]
    have hu : P.length + Layers.size 0 L+1 < M.length := by
      rw [he,List.length_append,ht];exact Nat.add_lt_add_left (h.shape _ _ _).len _
    have hv' := edge_value hh hc hv ha hd hu
      (by rw [← ht,he,Blocks.col_right,Nat.add_comm 1];exact (h.shape _ _ _).next)
    have hold := advance_history hh hc hv ha hd (by omega) old
    obtain ⟨x,hx,ho⟩ := ih hl he (by rw [ht,hv']) (isOT_add ha (single hd).1) (by rw [ht];exact hold)
      hs hs' hg
    rw [ht] at ho
    exact ⟨x,hx,(hx.rung _ _).prepend hh hc hv ha hd (by omega) h.lt (unit_gt hd a).le ho⟩

#print axioms Frame.rung


theorem Frame.above (h : Frame N 0 z s d k Q) (hi : i ≤ n+1) (hl : l ≤ k)
    (ht : Principal.standard (N ++ suffixAt d k n i l))
    (hs : isOT (F 0 s) = true) (hs' : s < E0) (hg : ∀ m, Gap s (tower s z (m+1))) :
    term s (n+1) < evaluate (N ++ suffixAt d k n i l) := by
  let M := N ++ suffixAt d k n i l
  let ρ := valuation M
  have hc : Cons M ρ := consistent ht.1 ht.2
  have hf := h.shape n i l
  have ha : Atomic M := ⟨List.length_pos_iff.mp (Nat.zero_lt_of_lt hf.len),
    fun _ hu hu' => hf.later hu hu'⟩
  have hv : ρ.v 0 = z := by
    rw [(hc _ (Nat.zero_lt_of_lt hf.len)).2,vRhs,if_pos (e1_of_col hf.root)]
  have hold : History M ρ 0 z := fun t hh => (Nat.not_lt_zero _ (mem_ancL_lt hh)).elim
  obtain ⟨x,hx,ho⟩ := h.rung (P := []) hi hl rfl hc hv rfl hold hs hs' hg
  change ρ.o 0 = _ at ho
  have hu := Forest.atom hc ha ht.1 ht.2 (by rw [ho];exact (hx.rung _ _).ot)
  rw [hu.value ht.1 ht.2,ho]
  have hh := tip_upper s x (n+1-i) i
  rw [Nat.sub_add_cancel hi] at hh
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hh⟩)⟩)

end Ytosk.Inverse.Index
namespace Ytosk.Inverse.Index
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b s : T} {α β γ : Term}
open Googology.Goals Relation
open TrioCofPsi (psiOmega)
variable (X : exbE0.State)
open TrioSucc (auState sX sR sI sZ ladder towerT towerMatrix)
open Locate
variable (Y : exbE0.State)

variable {l : Nat}

theorem cap_above (he : X.1 = Y.1.addT Term.t1) (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = false)
    (hi : i ≤ n+1) (hl : l ≤ sI Y.1-1)
    (hs : Principal.standard (matrix Y ++ rail (sR Y.1) (sI Y.1-1) (n+1) ++ [(sR Y.1+i,l,0)])) :
    term (readTerm Y.1) (n+1) <
      evaluate (matrix Y ++ rail (sR Y.1) (sI Y.1-1) (n+1) ++ [(sR Y.1+i,l,0)]) := by
  rw [List.append_assoc] at hs ⊢
  exact (frame Y hn hz).above hi hl hs ((read_ot _).mpr (trioSource Y).2.1)
    ((read_lt _ _).mpr Y.2.2) (step_gap X Y he)

#print axioms cap_above
end Ytosk.Inverse.Index

