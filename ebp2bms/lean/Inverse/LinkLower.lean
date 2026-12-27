import Inverse.IndexSup

/-! # Lowering the last column of a standard extension -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d k r : Nat} {L K : List (Mat × T)} {a b s x y : T}

open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
open TrioSucc (sZ sR sI towerMatrix)
open Extension (next member member_dom)
variable (X : exbE0.State)

namespace LinkFirst
open Term (exbOT)
open TrioStd TrioCofPsi
open TrioSucc (lastExp auState towerT)
open Locate
variable {X} {α : Term}
open Principal (standard)
open Sibling
variable {t u q l : Nat} {ρ : Valn}

theorem erase_mark (hd : 0 < d) (hs : Principal.standard (P ++ [(d,r,t)])) :
    Principal.standard (P ++ [(d,r,0)]) := by
  cases t with
  | zero => exact hs
  | succ t =>
    let N := P ++ [(d,r,t+1)]
    have h : SInvX N := (sInvX_std' hs.1).resolve_left hs.2
    have hc : col N P.length = (d,r,t+1) := Blocks.col_right _ _ 0
    have hl : P.length < N.length := by simp [N]
    obtain ⟨q,hq⟩ := par2_exists h.e00 h.r01 h.r12 (by rw [e2_of_col hc];omega :
      0 < entry N 2 P.length)
    have hp := par1_of_par2 h.z2 h.loc.2.1 hl hq
    have hv := Levels.pred_level h hp
    have he := anc0_e0_lt (anc0_of_par N 1 q P.length hp) (par_lt _ _ _ _ hp).ne
    rw [e1_of_col hc] at hv
    rw [e0_of_col hc] at he
    obtain ⟨_,_,_,hh,_⟩ := (par2_iff N hl).mp hq
    have hu := h.z2 P.length
    change entry N 2 q < entry N 2 P.length at hh
    rw [e2_of_col hc] at hu hh
    have hz : col N q = (entry N 0 q,entry N 1 q,0) := by
      rw [col_eq_entries,show entry N 2 q = 0 by omega]
    have hv' : Copy N P q (d-entry N 0 q) (r-entry N 1 q) :=
      copy (Sibling.row _ _) hq hd rfl rfl
    simpa [Nat.add_sub_of_le he.le,Nat.add_sub_of_le (by omega : entry N 1 q ≤ r)] using
      (hv'.first hs hz).2

theorem erase (hd : 0 < d) (hs : Principal.standard (P ++ [(d,r,t)])) :
    Principal.standard (P ++ [(d,0,0)]) :=
  Levels.lower_index_all hd (erase_mark hd hs) (Nat.zero_le r)

theorem down (hd : 0 < i) (hi : i ≤ d) (hs : Principal.standard (P ++ [(d,r,t)])) :
    Principal.standard (P ++ [(i,0,0)]) := by
  suffices ∀ j ≤ d, 0 < j → Principal.standard (P ++ [(j,0,0)]) from this i hi hd
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => exact fun h => erase h hs
  | of_succ k _ ih =>
    intro hk
    have ht := ih (by omega)
    let N := P ++ [(k+1,0,0)]
    have h : SInvX N := (sInvX_std' ht.1).resolve_left ht.2
    have hc : col N P.length = (k+1,0,0) := Blocks.col_right _ _ 0
    have hp : 0 < P.length := by
      have he := h.e00
      by_contra! hm
      have he' := e0_of_col hc
      rw [Nat.eq_zero_of_le_zero hm] at he';omega
    obtain ⟨q,hq⟩ := par0_exists (M := N) (a := P.length) ⟨0,hp,by rw [h.e00,e0_of_col hc];omega⟩
    have hh := h.r0p P.length q hq
    rw [e0_of_col hc] at hh
    have hy : col N q = (k,entry N 1 q,entry N 2 q) := by rw [col_eq_entries];congr 1;omega
    have hv : Copy N P q 0 0 := copy (Sibling.row _ _) hq (by simp) rfl rfl
    exact erase hk (hv.first ht hy).2


def stop (d j n : Nat) := rail d (j+1) n ++ [(d+n,j,0)]

theorem extend_stop (hd : Placed 0 L) (hi : 0 < i) (hl : i ≤ j*2+2+n+1)
    (hs : Principal.standard (P ++ block j L ++ rail (j*2+2) (j+1) (n+1))) :
    Principal.standard (P ++ block j L ++ stop (j*2+2) j n ++ [(i,0,0)]) := by
  let N := P ++ block j L ++ rail (j*2+2) (j+1) (n+1)
  let B := P ++ block j L ++ rail (j*2+2) (j+1) n
  let p := P.length
  let q := (P ++ block j L).length
  have he : N = B ++ [(j*2+2+n,j+1,0)] := by simp [N,B,rail_append]
  have hq : q = p+Layers.size 0 L := by simp [q,p,block_len]
  have hb : B.length = q+n := by simp [B,q,Nat.add_assoc]
  have u : Layer N 0 p j L (valuation N) := layer_rail rfl
    (by rw [show (j+1)*2 = j*2+2 by omega]) hd.1 (consistent hs.1 hs.2)
  have h : Rail N q (j*2+2) j n := railway (Q := []) (by simp [N]) (by simp)
  have hu : p+Layers.size 0 L < N.length := by have := h.len;omega
  have hf := u.extra_one (by unfold Layers.size;omega) hu (e0_of_col (u.edge hu)) (e1_of_col (u.edge hu))
  rw [← hq] at hf
  have hp := h.first hf (le_refl n)
  rw [← hb] at hp
  have hh : Copy N B p (2+n) 0 := by
    rw [he] at hp ⊢
    exact copy (Sibling.row _ _) hp (by simp) (by
      have hr := e0_of_col u.root
      rw [he] at hr
      simp [hr];omega) rfl
  have hlen : p+1 < B.length := by unfold Layers.size span at hq;omega
  have hw : (expand N 2).take (B.length+1) = B ++ [(j*2+2+n,j,0)] := by
    simpa only [← Nat.add_assoc,Nat.add_zero] using (hh.first hs u.root).1
  obtain ⟨hk,hc⟩ := hh.after (by omega : 1 < B.length-p)
  have hv : col N (p+1) = (j*2+1,j+1,1) := by
    rw [u.part 1 (by decide) (by decide),Nat.add_comm 1];rfl
  rw [e0_of_col hv,e1_of_col hv,e2_of_col hv,ite_self,Nat.add_zero] at hc
  have hg := (Sibling.extend ⟨.exp 2 hs.1,expand_ne_SRO hs.1 _⟩ hw hk hc).2
  rw [stop,← List.append_assoc]
  exact down hi (by omega) hg


def lastPart (j n : Nat) (K : List (Mat × T)) :=
  block j K ++ stop (j*2+2) j n

theorem deep (hd : Placed 0 K) (hi : i < (lastPart j n K).length) :
    j*2 ≤ entry (lastPart j n K) 0 i := by
  by_cases he : i < (block j K).length
  · rw [lastPart,← entry_take _ _ he,List.take_left]
    cases i with
    | zero => rw [part_eq];exact le_rfl
    | succ i => exact ((alone hd j z).later (by omega) he).le
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
  rw [lastPart,stop,Blocks.ent_right]
  by_cases ht : i < n
  · rw [← entry_take _ _ (show i < (rail (j*2+2) (j+1) n).length by simpa),List.take_left,
      e0_of_col (rail_col ht)];omega
  have hi' : i = (rail (j*2+2) (j+1) n).length+0 := by
    simp only [lastPart,stop,List.length_append,List.length_singleton,rail_len] at hi ⊢;omega
  rw [hi',Blocks.ent_right]
  exact (by omega : j*2 ≤ j*2+2+n)

theorem replay_stop (hd : Placed 0 K)
    (hs : Principal.standard (P ++ block j L ++ block (j+1) K ++
      rail ((j+1)*2+2) (j+1+1) (n+1))) :
    Principal.standard (P ++ block j L ++ lastPart (j+1) n K ++ tailBlock j L) := by
  have ht := extend_stop hd (by omega : 0 < j*2+1+1) (by omega) hs
  let A := P ++ [(j*2,j,0)]
  let B := tailBlock j L ++ lastPart (j+1) n K
  have he : P ++ block j L ++ lastPart (j+1) n K = A ++ B := by simp [A,B,part_eq]
  have hu : Principal.standard (A ++ B ++ [(j*2+1+1,0,0)]) := by
    rw [← he,lastPart,← List.append_assoc (P ++ block j L)];exact ht
  have hh : expand (A ++ B ++ [(j*2+1+1,0,0)]) 2 = A ++ B ++ B := by
    apply twice (k := j+1) (r := 1) rfl (by simp [B,tailBlock])
    intro t ht ht'
    by_cases hi : t < (tailBlock j L).length
    · rw [show B = _ ++ _ from rfl,← entry_take _ _ hi,List.take_left]
      cases t with
      | zero => omega
      | succ i => exact band_min (Nat.lt_of_succ_lt_succ hi)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    rw [show B = _ ++ _ from rfl,List.length_append] at ht'
    rw [show B = _ ++ _ from rfl,Blocks.ent_right]
    exact lt_of_lt_of_le (by omega : j*2+1 < (j+1)*2) (deep hd (Nat.lt_of_add_lt_add_left ht'))
  have hg : Principal.standard (A ++ B ++ B) :=
    hh ▸ (show Principal.standard (expand _ 2) from ⟨.exp 2 hu.1,expand_ne_SRO hu.1 _⟩)
  rw [he]
  rw [show A ++ B ++ B = A ++ B ++ tailBlock j L ++ lastPart (j+1) n K from
    (List.append_assoc _ _ _).symm] at hg
  simpa only [List.take_left] using Sibling.take (i := (A ++ B ++ tailBlock j L).length) hg

#print axioms down
#print axioms extend_stop
#print axioms replay_stop
end LinkFirst
end Ytosk.Inverse.Index

