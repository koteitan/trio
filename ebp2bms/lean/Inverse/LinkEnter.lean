import Inverse.LinkLine

/-! # The first comparison at the shortened row -/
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

open LinkCell (Linked)

theorem Plan.rise (h : Plan M j a s x d r Q) (ha : isOT a = true) (n : Nat) :
    0 < d ∧ isOT x = true ∧ add x one < s ∧
    Rise (M ++ rail d r (n+1)) (j*2) j a s (tower s (Om (add x one)) n) := by
  induction h with
  | single hk a =>
    exact ⟨by decide,ha,Ytosk.add_lt_add_left a (hk.arg_small.1.outer hk.arg_small.2).pos,
      rise_rail hk _ _ _⟩
  | @two L K hd hk j a =>
    let x := add a (unit L)
    have ht : one < unit K := (hk.arg_small.1.outer hk.arg_small.2).pos
    refine ⟨by omega,isOT_add ha (Layers.single hd).1,Ytosk.add_lt_add_left _ ht,?_⟩
    rw [List.append_assoc,show (j+1)*2+2 = (j+1+1)*2 by omega]
    exact (rise_rail hk (j+1) n x).cons hd
  | cons hd _ ih =>
    obtain ⟨he,hx,hl,hh⟩ := ih (isOT_add ha (Layers.single hd).1)
    rw [List.append_assoc];exact ⟨he,hx,hl,hh.cons hd⟩

def startRow (X : exbE0.State) (n : Nat) := matrix X ++ rail (sR X.1) (sI X.1-1) n
def target (X : exbE0.State) (n : Nat) := readTerm (exbOT.step (member X (n+1)) 0).1

theorem row_path (h : Linked X.1) (n : Nat) : Trace 0 (startRow X (n+1)) := by
  rw [startRow,← shape_row (next X) X rfl h.info.1 h.info.2.2]
  exact row_trace (next X) X rfl h.info.1 h.info.2.2 _

theorem bracket (h : Linked X.1) (n : Nat) :
    evaluate (startRow X n) < target X n ∧ target X n < evaluate (startRow X (n+1)) := by
  constructor
  · apply lt_of_le_of_lt _ (NextLayer.mid h.info.2.1 n 0)
    cases n with
    | zero =>
      rw [Extension.member_zero,startRow,show rail _ _ 0 = [] from rfl,List.append_nil,eval _ h.info.1]
    | succ n =>
      rw [startRow,← shape_row (next X) X rfl h.info.1 h.info.2.2]
      exact (sandwich (next X) X rfl h.info.1 h.info.2.2 n).2.le
  obtain ⟨_,ho,hl,hr⟩ := (data h).rise rfl n
  have hs := (row_path h n).line.last.std
  have hx := LinkCell.Shifted.lt_add (readTerm (X.1.fs .nil))
  have hg := gap ((read_ot _).mpr (trioSource X).2.1) ((read_lt _ _).mpr X.2.2)
    (isOT_add ho isOT_one) ((z_le _).trans_lt hx) hl
  have hv : evaluate (startRow X (n+1)) =
      midway (readTerm X.1) (add (readTerm (X.1.fs .nil)) one) n :=
    (hr.roots hs.1 (hg.iterate (psi_lt_psi.mpr (.inl hl)) n)).value hs.1 hs.2
  rw [hv,target,Band.actual h.info.2.1]
  exact midway_lt _ _ hx

def short (X : exbE0.State) (n : Nat) :=
  startRow X n ++ [(sR X.1+n,sI X.1-1-1,0)]

theorem enter_short (h : Linked X.1) (n : Nat)
    (nextVisit : ∀ c : Cursor, c.Valid → c.pivot = short X n → Visit (compareTerm (target X n)) c M) :
    Found (compareTerm (target X n)) M := by
  let A := startRow X n
  let r := sI X.1-1-1
  let d := sR X.1+n
  have er : r+1 = sI X.1-1 := Nat.sub_add_cancel (data h).positive
  have he : startRow X (n+1) = A ++ [(d,r+1,0)] := by
    rw [startRow,rail_append,← List.append_assoc,er];rfl
  obtain ⟨hl,hu⟩ := bracket h n
  have hf := row_path h n
  have hd : 0 < d := Nat.add_pos_left ((data h).rise rfl n).1 _
  rw [he] at hf hu
  apply enter hf.found _ hu (live_last _ _ _ hd)
  · intro c hc ht hs
    rw [List.length_append,List.length_singleton,Nat.add_sub_cancel] at hs
    exact nextVisit c hc (pivot_row hd hc ht hs hf.line.last.std)
  intro i hi
  rw [List.length_append,List.length_singleton] at hi
  apply lt_of_le_of_lt _ hl
  rcases (show i ≤ A.length by omega).eq_or_lt with he|he
  · rw [he,List.take_left]
  have hh := hf.line.lt he (by simp)
  rw [List.take_left] at hh;exact hh.le

theorem solo_hit (h : Linked X.1) (hs : Solo X.1) (n : Nat) :
    Hit (exbOT.step (member X (n+1)) 0) (first h n) := by
  have ht : appendix X.1 0 = [] := by
    cases he : X.1 with
    | nil => rfl
    | cons a b c => rw [he] at hs;cases c <;> first | rfl | contradiction
  have he : (first h n).1 = short X n := by
    change matrixAt X n = _
    rw [matrixAt,suffix,ht,List.append_nil,stop,Nat.sub_add_cancel (data h).positive,
      ← List.append_assoc];rfl
  have hv : evaluate (first h n).1 = target X n :=
    val_unique (evaluate_val (first h n).2.1 (first h n).2.2) (val h n)
  apply enter_short h n
  intro c _ hc
  rw [← he] at hc
  rw [← hc] at hv ⊢
  exact .here (by rw [compareTerm,if_pos hv])

#print axioms bracket
#print axioms solo_hit
end LinkFirst
end Ytosk.Inverse.Index

