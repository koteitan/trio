import Inverse.IndexLastRail
import Inverse.IndexDoubleStep

/-! # The ladder after a limit index ends at a smaller subscript -/
namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d : Nat} {L : List (Mat × T)} {ρ : Valn} {a b s : T}

theorem rise_rail (hd : Placed 0 L) (j n : Nat) (a : T) :
    Rise (block j L ++ rail ((j+1)*2) (j+1) (n+1)) (j*2) j a (add a (unit L))
      (tower (add a (unit L)) (Om (add a one)) n) := by
  have hh : Shape (block j L) (j*2) j := (alone hd j a).toShape
  have hl := hh.len
  refine ⟨⟨by simp;omega,?_,?_,?_⟩,unit_gt hd a,?_⟩
  · rw [← col_take _ (by omega : 0 < (block j L).length),List.take_left,hh.root]
  · rw [← col_take _ hl,List.take_left];exact hh.next
  · intro t ht hi
    by_cases he : t < (block j L).length
    · rw [← entry_take _ _ he,List.take_left];exact hh.rest _ ht he
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
    rw [Blocks.ent_right]
    exact lt_of_lt_of_le (by omega : j*2+1 < (j+1)*2)
      (greater (by rw [List.length_append] at hi;omega))
  intro P M ρ he hc hv ha hg
  rw [← List.append_assoc] at he
  have h := layer_rail he rfl hd.1 hc
  have hr := railway (Q := []) (M := M) (P := P ++ block j L) (d := (j+1)*2)
    (j := j) (n := n) (by rw [List.append_nil,he]) (by simp)
  rw [List.length_append,block_len] at hr
  exact end_rail h hc hv ha hd hr rfl (by
    rw [he,List.length_append,List.length_append,block_len,rail_len,Nat.add_assoc _ n]) hg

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

def Row (M : Mat) (d k j : Nat) (a s : T) :=
  ∃ x, z < x ∧ x < s ∧ (isOT a = true → isOT x = true) ∧
    ∀ n, Rise (M ++ rail d k (n+1)) (j*2) j a s (tower s (Om x) n)

theorem row_last {L : List (Mat × T)} (hd : Groups.Placed 0 L) (j : Nat) (a : T) :
    Row (block j L) ((j+1)*2) (j+1) j a (add a (Layers.unit L)) := by
  have hu : one < Layers.unit L := (hd.arg_small.1.outer hd.arg_small.2).pos
  exact ⟨add a one,(z_le a).trans_lt (lt_add_principal _ _ _),add_lt_add_left a hu,
    fun ha => isOT_add ha rfl,fun n => rise_rail hd j n a⟩

theorem Row.cons {L : List (Mat × T)} {k : Nat}
    (h : Row N d k (j+1) (add a (Layers.unit L)) s) (hd : Groups.Placed 0 L) :
    Row (block j L ++ N) d k j a s := by
  obtain ⟨x,hx,hl,ho,hg⟩ := h
  refine ⟨x,hx,hl,fun ha => ho (isOT_add ha (Layers.single hd).1),?_⟩
  intro n
  rw [List.append_assoc]
  exact (hg n).cons hd

theorem rows (h : AllNil α) (ho : Term.OT α) (hn : α ≠ .nil) :
    ∀ j r a, (auState (j*2) r false (j+1) α).2.2.1 = false →
      Row (ofL (addUnits (j*2) r false (j+1) α))
        (auState (j*2) r false (j+1) α).1 ((auState (j*2) r false (j+1) α).2.2.2-1)
        j a (add a (readTerm α)) := by
  induction α with
  | nil => contradiction
  | cons x b t _ _ ih =>
    have hz := zeros h ho
    obtain ⟨rfl,hb,ht⟩ := h
    intro j r a hs
    have hu := (read_ot _).mpr ho
    have hot := (read_ot t).mp (isOT_psi_iff.mp hu).2.2.1
    by_cases hn : b = .nil
    · subst b
      exact (Bool.noConfusion ((stay (hz.1 rfl) (j*2) (j*2+1) (j+2)).symm.trans hs))
    obtain ⟨hd,he⟩ := body hb ((read_ot b).mp (isOT_psi_iff.mp hu).2.1) hn

    have hm : ofL (addUnits (j*2) r false (j+1) (.cons .nil b t)) =
        block j (digits (peelOne b)) ++ ofL (addUnits ((j+1)*2) (j*2+1) false (j+1+1) t) := by
      rw [addUnits,if_neg (mt beq_iff_eq.mp hn),ofL,List.map_append]
      congr 1
      · change (j*2,j,0)::(j*2+1,j+1,1)::ofL (mulUnits (j*2+1) (j+1) (peelOne b)) = _
        rw [layout,block,headPair,Nat.add_comm 1 (j*2),show 2+j*2 = j*2+1+1 by omega]
        rfl
      rw [show (j+1)*2 = j*2+2 by omega];rfl
    have he' : auState (j*2) r false (j+1) (.cons .nil b t) =
        auState ((j+1)*2) (j*2+1) false (j+2) t := by
      rw [auState,if_neg (mt beq_iff_eq.mp hn),show (j+1)*2 = j*2+2 by omega]
    rw [he'] at hs ⊢
    rw [hm]
    by_cases hnil : t = .nil
    · subst t
      have hh := row_last hd j a
      rw [he] at hh
      rw [show ofL (addUnits ((j+1)*2) (j*2+1) false (j+1+1) .nil) = [] from rfl,List.append_nil]
      exact hh
    have hf := ih ht hot hnil (j+1) (j*2+1) (add a (Layers.unit (digits (peelOne b)))) hs
    have hh := Row.cons hf hd
    rw [he,combine hu] at hh
    exact hh


theorem row (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = false) :
    Row (matrix Y) (sR Y.1) (sI Y.1-1) 0 z (readTerm Y.1) := by
  simpa only [add_z_left] using rows (allNil_of_state Y) Y.2.1 hn 0 0 z hz

def midway (s x : T) (n : Nat) := psi z (psi s (tower s (Om x) n) z) z
theorem mid_lt {x : T} (hl : x < s) (n : Nat) :
    term s n < midway s x n ∧ midway s x n < term s (n+1) := by
  have hh : tower s (Om x) n < tower s z (n+1) := by
    have ht := tower_rise (s := s) (show Om x < Om s from psi_lt_psi.mpr (.inl hl)) n
    rw [show Om s = psi s z z from rfl,tower_move] at ht
    exact ht
  have hw {a b : T} (h : a < b) :
      psi z (psi s a z) z < psi z (psi s b z) z :=
    psi_lt_psi.mpr (.inr (.inl ⟨rfl,psi_lt_psi.mpr (.inr (.inl ⟨rfl,h⟩))⟩))
  exact ⟨hw (tower_rise (z_lt_psi _ _ _) n),hw hh⟩

theorem shape_row (he : X.1 = Y.1.addT Term.t1) (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = false)
    (n : Nat) :
    expand (matrix X) (n+1) = matrix Y ++ rail (sR Y.1) (sI Y.1-1) (n+1) := by
  rw [mapped,he,TrioSucc.expand_succ_lim hn hz]
  rw [← ladder_eq];exact List.map_append

theorem row_roots (he : X.1 = Y.1.addT Term.t1) (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = false) :
    ∃ x, x < readTerm Y.1 ∧ ∀ n, Stack.Roots (expand (matrix X) (n+1))
        (midway (readTerm Y.1) x n) := by
  obtain ⟨x,hx,hl,ho,hg⟩ := row Y hn hz
  have hh := gap (s := readTerm Y.1) ((read_ot _).mpr (trioSource Y).2.1)
    ((read_lt _ _).mpr Y.2.2) (ho rfl) hx hl
  refine ⟨x,hl,?_⟩
  intro n
  have hs := Std.exp (n+1) (standard X).1
  rw [shape_row X Y he hn hz] at hs ⊢
  exact (hg n).roots hs (hh.iterate (psi_lt_psi.mpr (.inl hl)) n)

#print axioms row_roots
end Ytosk.Inverse.Index
