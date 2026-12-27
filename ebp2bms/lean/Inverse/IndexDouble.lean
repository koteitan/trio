import Inverse.IndexClosure
import Inverse.IndexRise

/-! # Successor steps whose predecessor ends in a finite summand -/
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

theorem ladder_eq (d j n : Nat) : ofL (ladder d j n) = rail d j n := by
  simp [ofL,ladder,List.map_map,Function.comp_def,List.getD_eq_getElem?_getD,rail]

def ending (h : Nat × Nat × Bool × Nat) (n : Nat) := rail (h.2.1+1) (h.2.2.2-1) n
def Raised (M : Mat) (d j : Nat) (a s : T) (n : Nat) := Rise M d j a s (tower s z n)

theorem finite_raise (n : Nat) (h : AllNil α) (ho : Term.OT α) (ht : TrioStd.AllOne α) :
    ∀ d j r a, Raised ((d,j,0)::ofL (addUnits r d true (j+1) (.cons .nil .nil α)) ++
      ending (auState r d true (j+1) (.cons .nil .nil α)) n) d j a (add a (psi z z (readTerm α))) n := by
  induction α with
  | nil =>
    intro d j r a
    have hh := straight d j n a
    rw [rail_head] at hh
    exact hh
  | cons x y t _ _ ih =>
    obtain ⟨rfl,_,hh⟩ := h
    obtain ⟨rfl,ht⟩ := ht
    intro d j r a
    have hu := (read_ot _).mpr ho
    have hw := ih hh ((read_ot _).mp (isOT_psi_iff.mp hu).2.2.1) ht (d+1) (j+1) r (add a one)
    have hc := Rise.plain (a := a) hw
    have he : add (add a one) (psi z z (readTerm t)) =
        add a (psi z z (readTerm (.cons .nil .nil t))) := by
      apply combine
      exact isOT_psi_iff.mpr ⟨rfl,rfl,hu,le_rfl,by simp [comps]⟩
    rw [he] at hc
    exact hc

theorem raised_units (n : Nat) (h : AllNil α) (ho : Term.OT α) (hn : α ≠ .nil) :
    ∀ j r a, (auState (j*2) r false (j+1) α).2.2.1 = true →
      Raised (ofL (addUnits (j*2) r false (j+1) α) ++ ending (auState (j*2) r false (j+1) α) n)
        (j*2) j a (add a (readTerm α)) n := by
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
      exact finite_raise n ht hot (hz.1 rfl) (j*2) j (j*2) a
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
    · subst t;contradiction
    have hf := ih ht hot hnil (j+1) (j*2+1) (add a (Layers.unit (digits (peelOne b)))) hs
    have hh := Rise.cons hf hd
    rw [he,combine hu] at hh
    rw [List.append_assoc];exact hh


theorem raised (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = true) (n : Nat) :
    Raised (matrix Y ++ rail (sX Y.1+1) (sI Y.1-1) n) 0 0 z (readTerm Y.1) n := by
  simpa only [add_z_left] using raised_units n (allNil_of_state Y) Y.2.1 hn 0 0 z hz

def term (s : T) (n : Nat) := psi z (psi s (tower s z n) z) z

theorem read_tower (β : Term) (n : Nat) : readTerm (towerT β n) = tower (readTerm β) z n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [towerT,Term.psi,readTerm,ih];rfl

theorem step_value (he : X.1 = Y.1.addT Term.t1) (n : Nat) :
    readTerm (exbOT.step (trioSource X) n).1 = term (readTerm Y.1) n := by
  change readTerm (Term.fs (psiOmega X.1) (Term.idx (psiOmega X.1) n)) = _
  rw [he,TrioSucc.fs_psiOmega_succ,Term.psi,readTerm,read_tower];rfl

theorem step_gap (he : X.1 = Y.1.addT Term.t1) (n : Nat) :
    Gap (readTerm Y.1) (tower (readTerm Y.1) z (n+1)) := by
  have hh := (read_ot _).mpr (exbOT.step (trioSource X) (n+1)).2.1
  rw [step_value X Y he] at hh
  exact ⟨hh,z_lt_psi _ _ _⟩

theorem shape_double (he : X.1 = Y.1.addT Term.t1) (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = true)
    (n : Nat) :
    expand (matrix X) (n+1) = matrix Y ++ rail (sX Y.1+1) (sI Y.1-1) n := by
  rw [mapped,he,TrioSucc.expand_succ_pz hn hz]
  rw [← ladder_eq];exact List.map_append

theorem double_roots (he : X.1 = Y.1.addT Term.t1) (hn : Y.1 ≠ .nil) (hz : sZ Y.1 = true)
    (n : Nat) :
    Stack.Roots (expand (matrix X) (n+1)) (term (readTerm Y.1) n) := by
  have hs := Std.exp (n+1) (standard X).1
  rw [shape_double X Y he hn hz] at hs ⊢
  cases n with
  | zero => rw [show rail (sX Y.1+1) (sI Y.1-1) 0 = [] from rfl,List.append_nil];exact roots Y hn
  | succ n => exact Rise.roots (raised Y hn hz _) hs (step_gap X Y he n)

#print axioms double_roots
end Ytosk.Inverse.Index
