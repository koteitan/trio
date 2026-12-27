import Inverse.BandCases

/-! # Removing the whole last unit in the empty expansion -/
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

namespace LinkCell
open Term (exbOT)
open TrioStd TrioCofPsi
open TrioSucc (lastExp auState towerT)
open Locate
variable {X} {α : Term}

def units (α : Term) (j r : Nat) := ofL (addUnits (j*2) r false (j+1) α)

theorem peel (h : AllNil α) (ho : α.OT) (hs : Linked α) (n : Nat) :
    ∀ j r P, expand (P ++ topAt α j r n) 0 <+: P ++ units α j r := by
  induction α with
  | nil => exact (hs.nonzero rfl).elim
  | cons a b t _ _ ih =>
    intro j r P
    have hm : lastExp (.cons a b t) ≠ .nil := hs.nonzero
    have hall := h
    obtain ⟨rfl,hb,ht⟩ := h
    cases t with
    | nil =>
      change b.dom = Term.t1 at hs
      suffices expand (P ++ topAt (.cons .nil b .nil) j r n) 0 = P by
        rw [this];exact ⟨_,rfl⟩
      by_cases he : dropLastT b = .nil
      · obtain rfl := one_of_short hb hs he
        have he : topAt Term.tw j r n = OmegaTower.cell (j*2) j n ++ [(j*2+1,j+1,1)] := by
          rw [topAt,auState,if_neg (by decide),auState]
          dsimp only
          rw [show j*2+2-1 = j*2+1 by omega];rfl
        rw [show Term.cons .nil Term.t1 .nil = Term.tw from rfl,he,
          ← List.append_assoc,Shifted.expand_cells];simp [OmegaTower.runs]
      have hx : Split b := ⟨hs,he⟩
      have hn : b ≠ .nil := by rintro rfl;contradiction
      obtain ⟨hd,_⟩ := body hb (Term.OT_snd ho) hn
      obtain ⟨hk,_⟩ := shorter hb (Term.OT_snd ho) hx
      have ha : ofL (addUnits (j*2) r false (j+1) (.cons .nil b .nil)) =
          block j (digits (peelOne b)) := by
        rw [addUnits_last _ _ _ _ _ _ hn,part_eq,tailBlock,← layout (j*2+1)];rfl
      rw [topAt,ha,auState,if_neg (mt beq_iff_eq.mp hn),auState,lastExp,if_pos (by simp)]
      dsimp only
      rw [show j*2+2-1 = j*2+1 by omega,body_col,Nat.add_sub_cancel,
        ← show tailBlock j (digits (peelOne b)) = (j*2+1,j+1,1)::band (j*2+2) (j+1)
          (digits (peelOne b)) from rfl,snip hb hx]
      simpa only [chunk,List.append_assoc,show runs j n _ _ 0 = [] from rfl,List.append_nil]
        using expand_chunk P hd.1 hk.1 j n 0
    | cons c d u =>
      have hn : b ≠ .nil := by
        intro he
        have he' := (zeros hall ho).1 he
        subst b
        have ht' := (not_plain hall ho hm).2 (j*2) r (j+1)
        rw [auState,if_pos (by simp)] at ht'
        exact (Bool.noConfusion ((stay he' (j*2) (j*2+1) (j+2)).symm.trans ht'))
      let A := ofL ([j*2,j,0]::bodyU b (j*2+1) (j+1))
      have he : units (.cons .nil b (.cons c d u)) j r = A ++ units (.cons c d u) (j+1) (j*2+1) := by
        rw [units,addUnits,if_neg (mt beq_iff_eq.mp hn),ofL,List.map_append,
          show (j*2+2) = (j+1)*2 by omega];rfl
      have hx : topAt (.cons .nil b (.cons c d u)) j r n = A ++ topAt (.cons c d u) (j+1) (j*2+1) n := by
        rw [topAt,topAt,auState,if_neg (mt beq_iff_eq.mp hn),lastExp,if_neg (by simp),
          ← units,he,units,show (j+1)*2 = j*2+2 by omega]
        simp only [List.append_assoc]
      rw [hx,he,← List.append_assoc,← List.append_assoc]
      exact ih ht (Term.OT_tail ho) hs _ _ _

theorem Linked.peel_zero (h : Linked X.1) (n : Nat) :
    expand (Band.state X n).1 0 <+: matrix X := by
  rw [top_eq h.info.1 h.info.2.2]
  exact peel (allNil_of_state X) X.2.1 h n 0 0 []

theorem Linked.zero_hit (h : Linked X.1) (n : Nat) :
    ∃ b, Hit b (trio.step (Band.state X n) 0) :=
  roundTrip_iff.mp (restrict_trace (trace X) (h.peel_zero n)).round

theorem Linked.zero_lt (h : Linked X.1) (n k : Nat) :
    evaluate (expand (Band.state X n).1 0) <
    evaluate (expand (Band.state X n).1 (k+1)) := by
  have ht := (initial (line X) (h.peel_zero n)).2
  rw [eval X h.info.1] at ht
  rw [h.value n k,Band.actual h.info.2.1]
  apply ht.trans_lt
  refine psi_lt_psi_z_iff.mpr (.inr ⟨rfl,psi_lt_psi_z_iff.mpr (.inr ⟨rfl,?_⟩)⟩)
  cases n <;> exact z_lt_psi _ _ _

#print axioms Linked.zero_hit
#print axioms Linked.zero_lt
end LinkCell
end Ytosk.Inverse.Index

