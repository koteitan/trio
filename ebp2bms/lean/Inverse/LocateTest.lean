import Inverse.LocateDown

/-! # A finite certificate for arbitrary-depth families of inverse images -/
namespace Ytosk.Inverse.Locate
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}
open Markers (A B top F chunk push)
open Continuity Stack
open BMRank (rank)
variable {x : T}

def oneTerm : T → Bool
  | psi a b z => isOT (psi a b z)
  | _ => false

theorem oneTerm_iff : oneTerm x = true ↔ Single x := by
  cases x with
  | z => simp [oneTerm,Single]
  | psi a b c => cases c <;> simp [oneTerm,Single]

def readTest (M : Mat) : Bool :=
  let t := evaluate M
  isOT t && (summands t).all oneTerm &&
    decide ((summands t).Pairwise (fun a b => b ≤ a)) &&
    decide ((roots M).map (valuation M).o = summands t)

theorem readTest_iff (h : standard M) : readTest M = true ↔ Readable M := by
  simp only [readTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,oneTerm_iff]
  obtain ⟨r,hr⟩ := rk_std h.1 h.2
  have hc := consistent h.1 h.2
  constructor
  · rintro ⟨⟨⟨ho,hs⟩,hd⟩,he⟩
    refine ⟨h,ho,hs,hd,?_⟩
    intro P ρ _ hρ _
    have hh := cons_unique (Forest.inner ((sInvX_std' h.1).resolve_left h.2) hρ) hc hr
    rw [← he]
    exact List.map_congr_left fun i hi => (hh _ (mem_roots.mp hi).1).1
  intro hv
  refine ⟨⟨⟨hv.values.ot,hv.values.single⟩,hv.values.dec⟩,?_⟩
  simpa using hv.values.eq [] _ _ hc hr

def checkLine (k : Nat) (M : Mat) : Bool :=
  (List.range (M.length+1)).all (fun i => readTest (M.take i) && decide (evaluate (M.take i) < top k)) &&
  (List.range M.length).all (fun i => decide (evaluate (M.take i) < evaluate (M.take (i+1))))

theorem checkLine_iff (h : standard M) : checkLine k M = true ↔ Line k M := by
  simp only [checkLine,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    Nat.lt_succ_iff,readTest_iff (Sibling.take h)]
  exact ⟨fun ⟨h,g⟩ => ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2,g⟩,
    fun h => ⟨fun i hi => ⟨h.read i hi,h.small i hi⟩,h.step⟩⟩

def pathTest (k : Nat) (M : Mat) : Mat → List Nat → Bool
  | P,[] => decide (P = M)
  | P,1::ns => pathTest k M (expand P 1) ns
  | _,0::_ => false
  | P,(n+2)::ns =>
    let Q := expand P (n+2)
    decide (live P) && checkLine k Q && decide (evaluate Q < evaluate P) && pathTest k M Q ns

theorem trace_of_path {ns : List Nat} (h : Trace k P) (hh : pathTest k M P ns = true) :
    Trace k M := by
  induction ns generalizing P with
  | nil => simp [pathTest] at hh;exact hh ▸ h
  | cons n ns ih =>
    match n with
    | 0 => contradiction
    | 1 =>
      rw [pathTest,expand_one] at hh
      exact ih (h.take _) hh
    | n+2 =>
      simp only [pathTest,Bool.and_eq_true,decide_eq_true_eq] at hh
      obtain ⟨⟨⟨hl,hc⟩,he⟩,ht⟩ := hh
      have hs := h.line.last.std
      have hn : P ≠ [] := by rintro rfl;exact hl rfl
      exact ih (h.expandAt hn hl n ((checkLine_iff ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩).mp hc) he) ht

#print axioms checkLine_iff
#print axioms trace_of_path
end Ytosk.Inverse.Locate
