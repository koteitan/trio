import Inverse.LinkPlan

/-! # Computing the zeroth basic sequence member for a successor final exponent -/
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
variable {t q l : Nat} {ρ : Valn}

open LinkCell (Linked units not_plain)
def appendix : Term → Nat → Mat
  | .cons _ b (.cons _ _ .nil), j => tailBlock j (digits (peelOne b))
  | .cons _ _ t,j => appendix t (j+1)
  | .nil,_ => []

def Solo : Term → Prop
  | .cons _ _ .nil => True
  | _ => False

theorem unit_step {b t : Term} (h : b ≠ .nil) (j r : Nat) :
    units (.cons .nil b t) j r =
      block j (digits (peelOne b)) ++ units t (j+1) (j*2+1) := by
  rw [units,units,addUnits,if_neg (mt beq_iff_eq.mp h),ofL,List.map_append]
  congr 1
  · change (j*2,j,0)::(j*2+1,j+1,1)::ofL (mulUnits (j*2+1) (j+1) (peelOne b)) = _
    rw [layout,block,headPair,Nat.add_comm 1 (j*2),show 2+j*2 = j*2+1+1 by omega];rfl
  rw [show (j+1)*2 = j*2+2 by omega];rfl

theorem plan (h : AllNil α) (ho : α.OT) (hs : Linked α) :
    ∀ j r a, (Solo α → j = 0) →
      let v := auState (j*2) r false (j+1) α
      Plan (units α j r) j a (add a (readTerm α)) (add a (readTerm (α.fs .nil)))
        v.1 (v.2.2.2-1) (appendix α j) := by
  induction α with
  | nil => exact (hs.nonzero rfl).elim
  | cons a b t _ _ ih =>
    intro j r a' hj
    have hu := (read_ot _).mpr ho
    have hn : b ≠ .nil := by
      intro he
      have he' := (zeros h ho).1 he
      have ht' := (not_plain h ho hs.nonzero).2 (j*2) r (j+1)
      subst b
      rw [auState,if_pos (by simp)] at ht'
      exact (Bool.noConfusion ((stay he' (j*2) (j*2+1) (j+2)).symm.trans ht'))
    have hf := (read_ot _).mpr (Term.OTFS_thm _ .nil ho
      (by rw [(not_plain h ho hs.nonzero).1];decide) (by decide))
    obtain ⟨rfl,hb,ht⟩ := h
    obtain ⟨hd,he⟩ := body hb (Term.OT_snd ho) hn
    rw [unit_step hn,auState,if_neg (mt beq_iff_eq.mp hn),show j*2+2 = (j+1)*2 by omega]
    cases t with
    | nil =>
      change b.dom = Term.t1 at hs
      obtain rfl := hj trivial
      rw [show units .nil _ _ = [] from rfl,List.append_nil,
        show Term.fs (.cons .nil b .nil) .nil = .nil from Term.fs_psi_of_one_numeral hs 0,
        readTerm,readTerm,readTerm,← he,add_z_right]
      exact .single hd a'
    | cons c d u =>
      rw [Term.fs] at hf ⊢
      cases u with
      | nil =>
        change d.dom = Term.t1 at hs
        obtain ⟨rfl,hd',_⟩ := ht
        have hd0 : d ≠ .nil := by rintro rfl;contradiction
        obtain ⟨hk,he'⟩ := body hd' (Term.OT_snd (Term.OT_tail ho)) hd0
        have hp := Plan.two hd hk j a'
        rw [he,he',← show readTerm (.cons .nil d .nil) = psi z (readTerm d) z from rfl,combine hu] at hp
        rw [unit_step hd0,show units .nil _ _ = [] from rfl,List.append_nil,auState,
          if_neg (mt beq_iff_eq.mp hd0),show (j+1)*2+2 = (j+1+1)*2 by omega,
          show Term.fs (.cons .nil d .nil) .nil = .nil from Term.fs_psi_of_one_numeral hs 0]
        rw [show (j+1)*2+2 = (j+1+1)*2 by omega] at hp
        exact hp
      | cons e f v =>
        have hp := Plan.cons hd (ih ht (Term.OT_tail ho) hs (j+1) (j*2+1)
          (add a' (unit (digits (peelOne b)))) (by intro h;contradiction))
        rw [he,combine hu,combine hf] at hp
        exact hp

def matrixAt (X : exbE0.State) (n : Nat) :=
  matrix X ++ suffix (sR X.1) (sI X.1-1) n (appendix X.1 0)

theorem data (h : Linked X.1) :
    Plan (matrix X) 0 z (readTerm X.1) (readTerm (X.1.fs .nil))
      (sR X.1) (sI X.1-1) (appendix X.1 0) := by
  simpa only [add_z_left] using plan (allNil_of_state X) X.2.1 h 0 0 z (fun _ => rfl)

theorem standardAt (h : Linked X.1) (n : Nat) : Principal.standard (matrixAt X n) := by
  apply (data h).std (P := [])
  have ht := (trio.step (state (next X)) (n+1)).2
  change Principal.standard (expand (matrix (next X)) (n+1)) at ht
  rw [shape_row (next X) X rfl h.info.1 h.info.2.2] at ht
  exact ht

def first (h : Linked X.1) (n : Nat) : trio.State := ⟨matrixAt X n,standardAt h n⟩

theorem val (h : Linked X.1) (n : Nat) :
    Val (first h n).1 (readTerm (exbOT.step (member X (n+1)) 0).1) := by
  have ho := (read_ot _).mpr (exbOT.step (member X (n+1)) 0).2.1
  rw [Band.actual h.info.2.1] at ho ⊢
  have hs := standardAt h n
  have hg : Gap (readTerm X.1) (tower (readTerm X.1) (Om (readTerm (X.1.fs .nil))) n) :=
    ⟨ho,by cases n <;> exact z_lt_psi _ _ _⟩
  have hr := ((data h).twin (fun _ => rfl) n).roots hs.1 hg
  have hv := evaluate_val hs.1 hs.2
  unfold matrixAt at hv
  rw [hr.value hs.1 hs.2] at hv
  exact hv


open BMRank (rank)

theorem standard_eq (h : Linked X.1) (n : Nat) :
    (Band.state X n).1 = matrix X ++ rail (sR X.1) (sI X.1-1) (n+1) ++ replayTag X :=
  LinkCell.top_eq h.info.1 h.info.2.2 n

theorem lower (h : Linked X.1) (n : Nat) :
    rank (Extension.output _ (member_dom X n)) < rank (first h n) := by
  have hr := (data h).positive
  rw [Peel.lex]
  change TRIO.seqlex _ (matrixAt X n)
  rw [matrixAt,suffix,stop,Nat.sub_add_cancel hr]
  cases n with
  | zero =>
    rw [Extension.out_zero,show (Extension.output _ (Extension.source X)).1 = matrix X from
      Extension.agrees X h.info.1]
    exact TRIO.seqlex_prefix (by simp [rail]) _
  | succ n =>
    obtain ⟨_,r,_,hd,_,ht,h₀,_⟩ := (frame X h.info.1 h.info.2.2).end_col
    change TRIO.seqlex (Band.state X n).1 _
    rw [standard_eq h,List.append_assoc,TRIO.seqlex_append_cancel,List.append_assoc,TRIO.seqlex_append_cancel]
    cases hx : replayTag X with
    | nil => rw [hx] at ht;contradiction
    | cons c L =>
      rw [hx] at h₀
      change c = _ at h₀
      rw [h₀];left;unfold TRIO.collt;left;omega

theorem upper (h : Linked X.1) (n : Nat) :
    rank (first h n) < rank (trio.step (Band.state X n) 1) := by
  obtain ⟨_,_,_,_,_,ht,_⟩ := (frame X h.info.1 h.info.2.2).end_col
  have hr := (data h).positive
  rw [Peel.lex]
  change TRIO.seqlex (matrixAt X n) (expand (Band.state X n).1 1)
  rw [expand_one,standard_eq h,List.take_append,List.length_append,List.take_of_length_le (by omega),
    matrixAt,suffix,stop,rail_append,Nat.sub_add_cancel hr]
  simp only [List.append_assoc]
  rw [TRIO.seqlex_append_cancel,TRIO.seqlex_append_cancel]
  left;unfold TRIO.collt
  exact .inr ⟨rfl,.inl (by dsimp only;omega)⟩

def image (h : Linked X.1) (n : Nat) : Nat → trio.State
  | 0 => first h n
  | k+1 => trio.step (Band.state X n) (k+1)

theorem image_val (h : Linked X.1) (n k : Nat) :
    Val (image h n k).1 (readTerm (exbOT.step (member X (n+1)) k).1) := by
  cases k with
  | zero => exact val h n
  | succ k =>
    rw [← h.value]
    have hs := (trio.step (Band.state X n) (k+1)).2
    exact evaluate_val hs.1 hs.2

#print axioms standardAt
#print axioms image_val
#print axioms lower
#print axioms upper
end LinkFirst
end Ytosk.Inverse.Index

