import Inverse.SuccContext

/-! # Interleaving the two actual sequences at a successor subscript -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)

open TrioSucc (towerT)
def original (a : T) (n j : Nat) := gamS a (height a (n+1)) (Om a) j
def exactArg (a : T) (n j : Nat) := tower (succ a) (original a n j) (n+1)
def base (X : exbE0.State) := Term.psi (next X).1 .nil
def arg (X : exbE0.State) (n : Nat) := towerT (next X).1 (n+1)
def source (X : exbE0.State) (n : Nat) := member (next X) (n+1)

theorem base_eq : readTerm (base X) = Om (succ (readTerm X.1)) := by
  rw [base,Term.psi,readTerm,at_next];rfl

theorem arg_eq (n : Nat) : readTerm (arg X n) = height (readTerm X.1) n := by
  rw [arg,read_tower,at_next];rfl

theorem base_gt : (next X).1 ≠ .nil :=
  fun e => Term.not_lt_nil _ (e ▸ (show X.1 < (next X).1 from lt_addT_t1 _))

theorem base_large : Term.tW ≤ base X := by
  rw [← read_le,base_eq]
  exact le_psi_sub (one_le_of_ne_z ((z_le _).trans_lt (lt_succ_self _)).ne')

theorem neither {B : Term} (he : B.dom = base X) :
    B.dom ≠ .nil ∧ B.dom ≠ Term.t1 ∧ B.dom ≠ Term.tw := by
  rw [he]
  have hn := base_gt X
  unfold base Term.psi
  cases hx : (next X).1 with
  | nil => contradiction
  | cons => refine ⟨?_,?_,?_⟩ <;> intro h <;> cases h

theorem pass_actual (i : Nat) (Y : Term) :
    (arg X i).dom = base X ∧
    readTerm ((arg X i).fs Y) = tower (succ (readTerm X.1)) (readTerm Y) i := by
  induction i with
  | zero =>
    change (Term.cons (next X).1 .nil .nil).dom = _ ∧
      readTerm ((Term.cons (next X).1 .nil .nil).fs Y) = _
    have hd : (next X).1.dom = Term.t1 := dom_addT_t1 _
    rw [Term.dom_psi_nil_of_one hd,Term.fs_psi_nil_of_one hd]
    exact ⟨rfl,rfl⟩
  | succ i ih =>
    let B := arg X i
    obtain ⟨hn,hs,hw⟩ := neither X ih.1
    have hl : B.dom < Term.cons (next X).1 B .nil := by
      rw [← read_lt,show B.dom = _ from ih.1,base_eq,readTerm,at_next]
      exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,by unfold B; rw [arg_eq];exact z_lt_psi _ _ _⟩)
    change (Term.cons (next X).1 B .nil).dom = _ ∧
      readTerm ((Term.cons (next X).1 B .nil).fs Y) = _
    rw [Term.dom_psi_of_lt hn hs hw hl,Term.fs_psi_of_lt hn hs hw hl,
        Term.psi,readTerm,at_next,show readTerm (B.fs Y) = _ from ih.2]
    exact ⟨ih.1,rfl⟩

theorem next_original (a : T) (n j : Nat) :
    original a n (j+1) = psi a (exactArg a n j) z := by
  rw [original,gamS,pass];rfl

theorem tower_actual (n j : Nat) :
    readTerm (Term.tower X.1 (arg X (n+1)) j) = original (readTerm X.1) n j := by
  induction j with
  | zero => rw [Term.tower,Term.psi,readTerm];rfl
  | succ j ih =>
    rw [Term.tower,Term.psi,readTerm,(pass_actual _ _ _).2,ih,next_original];rfl

theorem actual (n j : Nat) :
    readTerm (exbOT.step (source X n) j).1 = psi z (exactArg (readTerm X.1) n j) z := by
  have he : (source X n).1 = Term.cons .nil (arg X (n+1)) .nil := Extension.member_eq _ _
  have hd := (pass_actual X (n+1) .nil).1
  obtain ⟨hn,hs,hw⟩ := neither X hd
  have hl : ¬ (arg X (n+1)).dom < Term.cons .nil (arg X (n+1)) .nil := by
    rw [hd,← he]
    rw [← read_lt]
    exact (((read_lt _ _).mpr (source X n).2.2).trans_le ((read_le _ _).mpr (base_large X))).not_gt
  have ht := Term.dom_psi_of_case4 hn hs hw hl
  change readTerm (Term.fs (source X n).1 (Term.idx (source X n).1 j)) = _
  rw [he,Term.idx,ht,if_neg (by decide),Term.fs_numeral hn hs hw hl,hd,
    show (base X).subOf = X.1.addT Term.t1 from rfl,fs_addT_t1,Term.psi,readTerm,
    (pass_actual _ _ _).2,tower_actual];rfl

theorem bracket (a : T) (n j : Nat) :
    original a n j < gamma a n j ∧ gamma a n j < original a n (j+1) := by
  induction j with
  | zero =>
    rw [next_original]
    exact ⟨psi_lt_psi_z_iff.mpr (.inr ⟨rfl,z_lt_psi _ _ _⟩),
      psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise (z_lt_psi _ _ _) (n+1)⟩)⟩
  | succ j ih =>
    rw [next_original,gamma_next,next_original]
    exact ⟨psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise ih.1 _⟩),
      psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise ih.2 _⟩)⟩

theorem between (n j : Nat) :
    readTerm (exbOT.step (source X n) j).1 < evaluate (expand (output X (n+1)).1 (j+2)) ∧
    evaluate (expand (output X (n+1)).1 (j+2)) < readTerm (exbOT.step (source X n) (j+1)).1 := by
  rw [actual,actual,evaluated]
  exact ⟨psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise (bracket _ _ _).1 _⟩),
    psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise (bracket _ _ _).2 _⟩)⟩


def rawStep (X : exbE0.State) (n i : Nat) :=
  ofL ((bmsAllL 2).step (embed (output X (n+1))) i).1

theorem raw_eq (n i : Nat) : rawStep X n i = expand (output X (n+1)).1 (i+1) := by
  rw [rawStep,embed,← expand_bridge (output X (n+1)).2.1]
  exact ofL_toL _

theorem raw_between (n j : Nat) :
    evaluate (rawStep X n j) < readTerm (exbOT.step (source X n) j).1 ∧
    readTerm (exbOT.step (source X n) j).1 < evaluate (rawStep X n (j+1)) := by
  rw [raw_eq,raw_eq]
  refine ⟨?_,(between X n j).1⟩
  cases j with
  | zero =>
    change evaluate (trio.step (output X (n+1)) 1).1 < _
    rw [first,before,actual]
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise (z_lt_psi _ _ _) (n+1)⟩)
  | succ j => exact (between X n j).2

theorem strict (n : Nat) : StrictMono (fun i => evaluate (rawStep X n i)) :=
  strictMono_nat_of_lt_succ fun i => (raw_between X n i).1.trans (raw_between X n i).2

theorem no_match (n i j : Nat) :
    ¬ Val (rawStep X n i) (readTerm (exbOT.step (source X n) j).1) := by
  intro h
  have he : evaluate (rawStep X n i) = readTerm (exbOT.step (source X n) j).1 := by
    refine val_unique ?_ h
    rw [raw_eq]
    exact evaluate_val (trio.step (output X (n+1)) (i+1)).2.1 (trio.step (output X (n+1)) (i+1)).2.2
  rcases le_or_gt i j with hi|hi
  · exact ((strict X n).monotone hi).not_gt ((raw_between X n j).1.trans_eq he.symm)
  exact ((strict X n).monotone (show j+1 ≤ i from hi)).not_gt (he.trans_lt (raw_between X n j).2)

#print axioms actual
#print axioms raw_between
#print axioms no_match
end Ytosk.Inverse.Index.SuccTower
