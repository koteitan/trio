import Inverse.IndexTwin

/-! # An executable extension to the exact one-step domain, including zero -/
namespace Ytosk.Inverse.Index.Extension
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
variable {M N P : Mat} {j i n d : Nat} {a b c : exbOT.State} {α β γ : Term}
open Googology.Goals Relation
open TrioCofPsi (psiOmega)
variable (X : exbE0.State)
open TrioSucc (auState sX sR sI sZ ladder towerT towerMatrix)
open Witness (low lowM num)
variable (Y : exbE0.State)



def next (X : exbE0.State) : exbE0.State :=
  ⟨X.1.addT Term.t1,OT_addT_t1 X.2.1 (allNil_of_state X),
    small (allNil_addT _ _ (allNil_of_state X) ⟨rfl,trivial,trivial⟩)⟩

def member (X : exbE0.State) (n : Nat) := exbOT.step (trioSource (next X)) n

theorem member_eq (n : Nat) : (member X n).1 = Term.psi .nil (towerT X.1 (n+1)) :=
  (TrioSucc.trioPsi_fs_succ (next X) X.1 rfl).1 n
theorem member_zero : member X 0 = trioSource X := trioSource_succ_step _ X rfl

def Domain (a : exbOT.State) := (∃ n, a = num n) ∨ ∃ X n, a = member X n
theorem source : Domain (trioSource X) := .inr ⟨X,0,(member_zero X).symm⟩
theorem of_dom (h : TrioDom a) : Domain a := by
  obtain ⟨α,ho,hl,he⟩ := h
  rw [show a = trioSource ⟨α,ho,hl⟩ from Subtype.ext he]
  exact source _

def zero : exbE0.State := ⟨.nil,by decide,by decide⟩

theorem step (n : Nat) : Domain (exbOT.step (trioSource X) n) := by
  by_cases h : X.1 = .nil
  · have he : trioSource X = Witness.low := by rw [show X = zero from Subtype.ext h];rfl
    exact .inl ⟨n,by rw [he,Witness.low_step]⟩
  rcases Term.dom_eq_one_or_tw _ X.2.1 (Term.lt_trans X.2.2 te0_lt_tW) h with hd|hd
  · obtain ⟨Y,he,_⟩ := previous X hd
    rw [show X = next Y from Subtype.ext he]
    exact .inr ⟨Y,n,rfl⟩
  exact of_dom (trioSource_limit_step_dom X hd n)

theorem domain_iff : Domain a ↔ TrioDom a ∨ ∃ b, TrioDom b ∧ exbOT.Rel a b := by
  constructor
  · rintro (⟨n,rfl⟩|⟨X,n,rfl⟩)
    · exact .inr ⟨trioSource zero,trioSource_dom _,by
        change exbOT.Rel (num n) Witness.low
        exact ⟨(by intro h;cases h),n,(Witness.low_step n).symm⟩⟩
    exact .inr ⟨_,trioSource_dom (next X),by
      exact ⟨(by intro h;cases h),n,rfl⟩⟩
  rintro (h|⟨b,⟨β,ho,hl,he⟩,_,n,rfl⟩)
  · exact of_dom h
  rw [show b = trioSource ⟨β,ho,hl⟩ from Subtype.ext he]
  exact step _ _

def depth : Term → Nat
  | .nil => 0
  | .cons _ t _ => depth t + 1

def count : Term → Nat
  | .nil => 0
  | .cons _ _ t => count t + 1

theorem depth_eq (n : Nat) : depth (towerT X.1 n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [towerT,Term.psi,depth,ih]

theorem count_eq (n : Nat) : count (num n).1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

/-- Internal formula. Use convert? for an input without a domain proof. -/
def translate : Term → Mat
  | .cons .nil (.cons β t .nil) .nil => ofL (towerMatrix β (depth t))
  | t => List.replicate (count t) (0,0,0)

theorem on_member (n : Nat) : translate (member X n).1 = ofL (towerMatrix X.1 n) := by
  rw [member_eq,towerT,Term.psi,Term.psi,translate,depth_eq]

theorem on_num (n : Nat) : translate (num n).1 = (Witness.zeros n).1 := by
  rw [Witness.zeros_eq]
  cases n with
  | zero => rfl
  | succ n => exact congrArg (fun k => List.replicate k (0,0,0)) (count_eq (n+1))

theorem agrees (hn : X.1 ≠ .nil) :
    translate (trioSource X).1 = matrix X := by
  rw [← member_zero X,on_member]
  cases hz : sZ X.1 with
  | false => rw [TrioSucc.towerMatrix_lim_zero hn hz];rfl
  | true => rw [TrioSucc.towerMatrix_pz hn hz,TrioSucc.expand_succ_pz hn hz];simp [ladder];rfl

theorem correct (h : Domain a) : Principal.standard (translate a.1) ∧ Val (translate a.1) (readTerm a.1) := by
  rcases h with ⟨n,rfl⟩|⟨X,n,rfl⟩
  · rw [on_num];exact ⟨(Witness.zeros n).2,Witness.zeros_val n⟩
  rw [on_member];exact ⟨(tower_data (next X) X rfl n).1,tower_val (next X) X rfl n⟩

def output (a : exbOT.State) (h : Domain a) : trio.State := ⟨translate a.1,(correct h).1⟩

def raw (a : exbOT.State) (h : Domain a) := embed (output a h)

theorem raw_member (n : Nat) (h : Domain (member X n)) :
    raw (member X n) h = rawTower (next X) X rfl n := by
  apply Subtype.ext
  change toL (translate (member X n).1) = towerMatrix X.1 n
  rw [on_member]
  rcases (trioStdL_iff _).mp (tower_standard (next X) X rfl n) with he|⟨M,_,he⟩
  · rw [he];rfl
  rw [he,ofL_toL]

theorem raw_source (hn : X.1 ≠ .nil) :
    raw (trioSource X) (source X) = exbToTrio (trioSource X) := by
  rw [raw,show output (trioSource X) (source X) = state X from Subtype.ext (agrees X hn),embed_eq]

theorem raw_zero : raw (trioSource zero) (source zero) = embed lowM := rfl

#print axioms domain_iff
#print axioms correct
#print axioms raw_member

def candidate : Term → Option exbOT.State
  | .cons .nil (.cons β t .nil) .nil =>
      if h : Term.OT β ∧ β < te0 then some (member ⟨β,h⟩ (depth t)) else none
  | t => some (num (count t))

theorem candidate_sound (h : candidate α = some a) : Domain a := by
  unfold candidate at h
  split at h
  · split at h
    · cases h;exact .inr ⟨_,_,rfl⟩
    contradiction
  cases h;exact .inl ⟨_,rfl⟩

theorem candidate_complete (h : Domain a) : candidate a.1 = some a := by
  rcases h with ⟨n,rfl⟩|⟨X,n,rfl⟩
  · cases n with
    | zero => rfl
    | succ n => exact congrArg (fun k => some (num k)) (count_eq (n+1))
  rw [member_eq,towerT,Term.psi,Term.psi,candidate,dif_pos X.2,depth_eq];rfl

def convert? (t : Term) : Option Mat :=
  match candidate t with
  | some a => if a.1 = t then some (translate t) else none
  | none => none

theorem convert_iff :
    convert? α = some M ↔ ∃ a : exbOT.State, Domain a ∧ α = a.1 ∧ M = translate a.1 := by
  constructor
  · unfold convert?
    cases he : candidate α with
    | none => simp
    | some a =>
      dsimp only
      split
      · rename_i ht; intro h
        exact ⟨a,candidate_sound he,ht.symm,by rw [ht];exact (Option.some.inj h).symm⟩
      simp
  rintro ⟨a,ha,rfl,rfl⟩
  simp [convert?,candidate_complete ha]

theorem convert_val (h : convert? α = some M) :
    Principal.standard M ∧ Val M (readTerm α) := by
  obtain ⟨a,ha,rfl,rfl⟩ := convert_iff.mp h
  exact correct ha

theorem convert_step (n : Nat) :
    convert? (exbOT.step (trioSource X) n).1 = some (output _ (step X n)).1 :=
  convert_iff.mpr ⟨_,step X n,rfl,rfl⟩

#guard convert? Term.tw = some [(0,0,0),(1,0,0)]
#guard convert? (Term.psi .nil (towerT Term.tw 2)) = some [(0,0,0),(1,1,1),(2,1,0),(1,1,1)]
#guard convert? (Term.numeral 3) = some [(0,0,0),(0,0,0),(0,0,0)]
#guard convert? Term.tW = none

#print axioms convert_val
#print axioms convert_step
end Ytosk.Inverse.Index.Extension
