import Inverse.OmegaBundleRead

/-! # Two ways of approaching the zeroth term of a tower -/
namespace Ytosk.Inverse.Index.OmegaTower.Bundle
open T Forest Levels
open Googology Googology.Trans.BMS Googology.Notation.ExBuchholz
open Googology.Trans.BMS.TrioSucc (towerMatrix)
open Extension (omegaIndex next member)
open Mountain (upper upper_ge)
open Term (exbOT)

variable {n k i j r p q t m l : Nat} {M : Mat} {ρ : Valn} {x y : T}

open Locate
open Extension (member_dom output)
variable {a : exbOT.State} {D : trio.State} {c : Cursor}

def origin (n : Nat) := exbOT.step (source (n+1)) 0

theorem origin_eq (n : Nat) : readTerm (origin n).1 = psi z (tower wT one (n+2)) z := by
  rw [origin,step_eq,value,(limit_seq _ _).2];rfl

theorem passage (k m : Nat) :
    (writeTerm (tower wT one (m+1))).dom = Term.tw ∧
    readTerm ((writeTerm (tower wT one (m+1))).fs (Term.numeral k)) = core k m := by
  induction m with
  | zero =>
    change (Term.cons Term.tw Term.t1 .nil).dom = _ ∧
      readTerm ((Term.cons Term.tw Term.t1 .nil).fs _) = _
    refine ⟨Term.dom_psi_of_one (by decide),?_⟩
    rw [Term.fs_psi_of_one_numeral (by decide),show Term.fs Term.t1 .nil = .nil by rw [Term.fs];rfl]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Term.repeatPrin,readTerm,ih];rfl
  | succ m ih =>
    rw [tower,writeTerm,show writeTerm z = Term.nil from rfl,Term.dom_psi_of_tw ih.1,Term.fs_psi_of_tw ih.1,Term.psi,readTerm,ih.2]
    exact ⟨rfl,rfl⟩

theorem actual (n k : Nat) : readTerm (exbOT.step (origin n) k).1 = tagValue n k := by
  have he : (origin n).1 = Term.cons .nil (writeTerm (tower wT one (n+2))) .nil :=
    read_inj (by rw [origin_eq,readTerm,read_write];rfl)
  have hh := passage k (n+1)
  change readTerm (Term.fs (origin n).1 (Term.idx (origin n).1 k)) = _
  rw [he,Term.idx,Term.dom_psi_of_tw hh.1,if_neg (by decide),Term.fs_psi_of_tw hh.1,Term.psi,
    readTerm,hh.2];rfl

theorem source_zero (n : Nat) : exbOT.step (origin n) 0 = member omegaIndex n := by
  apply Subtype.ext;apply read_inj
  rw [actual,member,step_value (next omegaIndex) omegaIndex rfl];rfl

theorem expansion (n k : Nat) : expand (first (n+1)).1 k = row n k := by
  let A := cap (n+1) (n+1) 0
  have hl : A.length = n+4 := cap_len _ _ _
  have ht : TRIO.srow A (A.length-1) = 0 := by
    rw [hl,show n+4-1 = n+1+2 by omega,← len];exact Sibling.row _ _
  have hp : par A (TRIO.srow A (A.length-1)) (A.length-1) = some (n+2) := by
    rw [ht,hl,show n+4-1 = n+1+2 by omega];exact OmegaTower.last_par le_rfl _
  change expand A k = _
  rw [expand_eq_gexp _ _ (by omega) (by
    intro h
    have hh := h.1
    rw [hl,show n+4-1 = n+1+2 by omega,← entry_eq,e0_of_col (last_col _ _ _)] at hh
    omega) hp,ht,hl,show n+4-1-(n+2) = 1 by omega]
  have hh : col A (n+2) = (n+2,1,0) := by simpa using spine (le_refl (n+1)) (n+1) 0
  have hc (j : Nat) : TRIO.gcopy A (n+2) 1 0 0 j = [(n+2,1,0)] := by
    simp [TRIO.gcopy,List.range'_succ,← entry_eq,e0_of_col hh,e1_of_col hh,e2_of_col hh]
  have he : A.take (n+2) = base n := by
    unfold A
    rw [cap,append,cap,List.append_assoc,← len,List.take_left]
  change TRIO.gexp A (n+2) 1 0 0 k = _
  simp only [TRIO.gexp,TRIO.gcopies,he,hc,row]
  congr 1
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ,List.flatMap_append,ih,List.replicate_succ'];rfl

theorem standard_row (n k : Nat) : Principal.standard (row n k) := by
  rw [← expansion];exact (trio.step (first (n+1)) k).2

theorem value (n k : Nat) : evaluate (row n (k+1)) = cappedValue n k n 1 := by
  have hs := standard_row n (k+1)
  rw [row_succ] at hs ⊢
  exact cap_eval hs le_rfl le_rfl

theorem below (n k : Nat) : evaluate (row n k) ≤ tagValue n k := by
  cases k with
  | zero =>
    rw [row,List.replicate_zero,List.append_nil]
    cases n with
    | zero => exact le_rfl
    | succ n => exact (base_lt _ (Nat.succ_pos _)).le
  | succ k => rw [value];exact (row_lt n k).le

theorem above (n k : Nat) : tagValue n k < evaluate (row n (k+1)) := by
  rw [value];exact cap_gt le_rfl _ _


theorem row_peak (n k : Nat) : PeakPrefix (row n (k+1)) := by
  induction k with
  | zero =>
    have he : row n 1 = base (n+1) := by rw [append];rfl
    rw [he];exact fun _ h => (row_path n).line.inc h
  | succ k ih =>
    intro j hj
    have he : row n (k+1+1) = row n (k+1) ++ [(n+2,1,0)] := row_succ _ _
    rw [he,List.length_append,List.length_singleton] at hj
    have hl : j ≤ (row n (k+1)).length := by omega
    apply lt_of_le_of_lt _ ((below n (k+1)).trans_lt (above _ _))
    rw [he,List.take_append_of_le_length hl]
    rcases hl.eq_or_lt with rfl|h
    · rw [List.take_length]
    exact (ih _ h).le

theorem origin_hit (n : Nat) : Hit (origin n) (first (n+1)) := first_hit _

theorem found (n k : Nat) : Found (compareTerm (evaluate (row n (k+1)))) (row n (k+1)) := by
  cases k with
  | zero =>
    rw [show row n 1 = base (n+1) by rw [append];rfl]
    exact (row_path n).found
  | succ k =>
    apply (row_peak n _).found (M:=(first (n+1)).1) (j:=k+2) _ (by omega)
      (hit_found (origin_hit n)) (live_cap _ _ _) _ _
    · rw [expansion,List.take_length]
    · change (cap _ _ _).length-1 < _
      simp [endAt];omega
    rw [hit_eval (origin_hit n)]
    have hr : exbOT.Rel (exbOT.step (origin n) (k+2)) (origin n) := by
      refine ⟨?_,_,rfl⟩
      intro he;have hh := origin_eq n;rw [he] at hh;contradiction
    have hl := (source_reach _ _).mp (.single hr)
    rw [actual] at hl
    exact (below _ _).trans_lt hl

theorem row_hit (n k : Nat) : ∃ a, Hit a (trio.step (first (n+1)) k) := by
  apply roundTrip_iff.mp
  change roundTrip (expand (first (n+1)).1 k) = true
  rw [expansion]
  cases k with
  | zero =>
    rw [row,List.replicate_zero,List.append_nil]
    have he := (row_path n).take (base n).length
    rw [append,cap,List.take_left] at he;exact he.round
  | succ k =>
    rw [roundTrip,Bool.and_eq_true,decide_eq_true_eq,← found_bounded]
    refine ⟨?_,found _ _⟩
    rw [value];exact capped_ot _ _ _ le_rfl

#print axioms actual
#print axioms expansion
#print axioms row_hit
end Ytosk.Inverse.Index.OmegaTower.Bundle

