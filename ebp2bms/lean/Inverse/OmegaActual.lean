import Inverse.OmegaExpand

/-! # The second expansion with the initial value prescribed by exbOT -/
namespace Ytosk.Inverse.Index.OmegaTower
open T Forest Levels
open Mountain (Copies printCol)
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
variable {d r p n k i t : Nat} {M P Q : Mat} {ρ : Valn}
variable {m j q l : Nat} {x : T}
open Groups (liftBy lift_shift)

open Term (exbOT)

def sub (n k : Nat) := exbOT.step (source (n+1)) (k+1)
def numeral (k : Nat) := Term.psi (Term.numeral (k+1)) .nil
def original (n k j : Nat) := gamS (natT k) (peak (n+1) k) (Om (natT k)) j
def exactArg (n k j : Nat) := tower wT (original n k j) (n+2)

theorem sub_eq (n k : Nat) : readTerm (sub n k).1 = psi z (peak (n+1) k) z := by
  rw [sub,step_eq,value,(limit_seq _ _).2];rfl

theorem successor (k : Nat) :
    (Term.numeral (k+1)).dom = Term.t1 ∧
    (Term.numeral (k+1)).fs .nil = Term.numeral k := by
  induction k with
  | zero => exact ⟨rfl,by change Term.fs (.cons .nil .nil .nil) .nil = _;rw [Term.fs];rfl⟩
  | succ k ih =>
    refine ⟨ih.1,?_⟩
    change Term.fs (.cons .nil .nil (.cons .nil .nil (Term.numeral k))) .nil = _
    rw [Term.fs];exact congrArg (Term.cons .nil .nil) ih.2

theorem num_eq (k : Nat) : readTerm (numeral k) = Om (idx k) := by
  rw [numeral,Term.psi,readTerm,idx,← Witness.read_num];rfl

theorem num_large (k : Nat) : Term.tW ≤ numeral k := by
  rw [← read_le,num_eq]
  exact le_psi_sub (Deep.one_le k)

theorem pass_actual (k i : Nat) (Y : Term) :
    (writeTerm (tower wT (Om (idx k)) i)).dom = numeral k ∧
    readTerm ((writeTerm (tower wT (Om (idx k)) i)).fs Y) = tower wT (readTerm Y) i := by
  induction i with
  | zero =>
    have he : writeTerm (Om (idx k)) = numeral k := read_inj (by rw [read_write,num_eq])
    rw [tower,he,numeral,Term.psi,Term.dom_psi_nil_of_one (successor k).1,Term.fs_psi_nil_of_one (successor k).1]
    exact ⟨rfl,rfl⟩
  | succ i ih =>
    let B := writeTerm (tower wT (Om (idx k)) i)
    have hn : B.dom ≠ .nil := by rw [show B.dom = _ from ih.1];intro h;cases h
    have hs : B.dom ≠ Term.t1 := by rw [show B.dom = _ from ih.1];intro h;cases h
    have hw : B.dom ≠ Term.tw := by rw [show B.dom = _ from ih.1];intro h;cases h
    have hl : B.dom < Term.cons (writeTerm wT) B .nil := by
      rw [← read_lt,show B.dom = _ from ih.1,num_eq,readTerm,read_write]
      exact psi_lt_psi.mpr (.inl (Deep.idx_lt k))
    rw [tower,writeTerm,writeTerm,Term.dom_psi_of_lt hn hs hw hl,Term.fs_psi_of_lt hn hs hw hl,
        Term.psi,readTerm,read_write,ih.2]
    exact ⟨ih.1,rfl⟩

theorem next_original (n k j : Nat) : original n k (j+1) = psi (natT k) (exactArg n k j) z := by
  rw [original,gamS,peak,pass];rfl

theorem tower_actual (n k j : Nat) :
    readTerm (Term.tower (Term.numeral k) (writeTerm (peak (n+1) k)) j) = original n k j := by
  have he : readTerm (Term.numeral k) = natT k := Witness.read_num k
  induction j with
  | zero => rw [Term.tower,Term.psi,readTerm,he];rfl
  | succ j ih =>
    rw [Term.tower,Term.psi,readTerm,he,peak,(pass_actual _ _ _).2,← peak,ih,next_original];rfl

theorem actual (n k j : Nat) : readTerm (exbOT.step (sub n k) j).1 = psi z (exactArg n k j) z := by
  let B := writeTerm (peak (n+1) k)
  have he : (sub n k).1 = Term.cons .nil B .nil := read_inj (by rw [sub_eq,readTerm];unfold B;rw [read_write];rfl)
  have hd : B.dom = numeral k := (pass_actual k (n+2) .nil).1
  have hn : B.dom ≠ .nil := by rw [hd];intro h;cases h
  have hs : B.dom ≠ Term.t1 := by rw [hd];intro h;cases h
  have hw : B.dom ≠ Term.tw := by rw [hd];intro h;cases h
  have hl : ¬ B.dom < Term.cons .nil B .nil := by
    rw [hd,← he,← read_lt,num_eq]
    have h := (read_le _ _).mpr (num_large k)
    rw [num_eq] at h
    exact (((read_lt _ _).mpr (sub n k).2.2).trans_le h).not_gt
  have ht := Term.dom_psi_of_case4 hn hs hw hl
  change readTerm (Term.fs (sub n k).1 (Term.idx (sub n k).1 j)) = _
  rw [he,Term.idx,ht,if_neg (by decide),Term.fs_numeral hn hs hw hl,hd,
    show (numeral k).subOf = Term.numeral (k+1) from rfl,(successor k).2,Term.psi,readTerm]
  have h := (pass_actual k (n+2) (Term.tower (Term.numeral k) B j)).2
  change readTerm (B.fs _) = _ at h
  rw [h,show readTerm (Term.tower (Term.numeral k) B j) = _ from tower_actual _ _ _];rfl

#print axioms actual

theorem bracket (n k j : Nat) :
    original n k j < gamma n k j ∧ gamma n k j < original n k (j+1) := by
  induction j with
  | zero =>
    rw [next_original]
    refine ⟨psi_lt_psi_z_iff.mpr (.inr ⟨rfl,z_lt_psi _ _ _⟩),?_⟩
    have hl : Om (idx k) < psi wT (Om (natT k)) z := psi_lt_psi.mpr (.inl (Deep.idx_lt _))
    have hh := tower_rise (s := wT) hl (n+1)
    rw [tower_move] at hh
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,hh⟩)
  | succ j ih =>
    rw [next_original,gamma_next,next_original]
    exact ⟨psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise ih.1 _⟩),
      psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise ih.2 _⟩)⟩

theorem between (n k j : Nat) :
    readTerm (exbOT.step (sub n k) j).1 < evaluate (expand (runs 0 0 (n+1) (k+1)) (j+2)) ∧
    evaluate (expand (runs 0 0 (n+1) (k+1)) (j+2)) < readTerm (exbOT.step (sub n k) (j+1)).1 := by
  rw [actual,actual,second_value]
  exact ⟨psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise (bracket n k j).1 _⟩),
    psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise (bracket n k j).2 _⟩)⟩

theorem exact_ot (n k j : Nat) : isOT (psi z (exactArg n k j) z) = true := by
  rw [← actual];exact (read_ot _).mpr (exbOT.step _ _).2.1

theorem exact_node (n k j r : Nat) : isOT (psi (natT r) (exactArg n k j) z) = true :=
  isOT_psi_iff.mpr ⟨isOT_natT _,isOT_arg (exact_ot n k j),rfl,z_le _,fun _ h =>
    comps_lt (exact_ot _ _ _) _ (comps_mono (z_le _) h)⟩

#print axioms between
end Ytosk.Inverse.Index.OmegaTower
