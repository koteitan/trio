import Inverse.SuccPeak

/-! # Taking one column of the next copy -/
namespace Ytosk.Inverse.Index.SuccTower
open T Forest
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT)
open Extension (next member)
variable {M P N Q : Mat} {ρ : Valn} {a b s x y : T} {n m d p r i j k t : Nat}
variable (X : exbE0.State)

open Locate
open OmegaTower (PeakPrefix)

def endValue (a x : T) (n j : Nat) := gamS a (height a (n+1)) (Om x) j

theorem end_step (a x : T) (n j : Nat) :
    endValue a x n (j+1) = psi a (tower (succ a) (endValue a x n j) (n+1)) z := by
  rw [endValue,gamS,pass];rfl

def tipped (d r n j : Nat) := train d r n j ++ [(d+(n+2)*j,r,0)]

theorem tipped_next (d r n j : Nat) :
    tipped d r n (j+1) = cell d r n ++ tipped (d+(n+2)) r n j := by
  rw [tipped,train_next,tipped,List.append_assoc,Nat.mul_succ,
      show d+((n+2)*j+(n+2)) = d+(n+2)+(n+2)*j by omega]

theorem tipped_read (d r n j : Nat) (a x : T) :
    Tail (tipped d r n j) d r a x (endValue a x n j) := by
  induction j generalizing d with
  | zero => simp only [tipped,Nat.mul_zero,Nat.add_zero];exact Tail.tip _ _ _ _
  | succ j ih => rw [tipped_next,end_step];exact (ih _).prepend

theorem last_copy (d r n j : Nat) :
    train d r n (j+1) = train d r n j ++ cell (d+(n+2)*j) r n := by
  induction j generalizing d with
  | zero => rw [train_next,show train _ _ _ 0 = [] from rfl,List.append_nil,Nat.mul_zero,Nat.add_zero];rfl
  | succ j ih =>
    rw [train_next,ih,train_next,List.append_assoc,Nat.mul_succ,
      show d+((n+2)*j+(n+2)) = d+(n+2)+(n+2)*j by omega]

def tip (X : exbE0.State) (n j : Nat) : trio.State :=
  ⟨(rawStep X n (j+1)).take ((rawStep X n j).length+1),Sibling.take (raw_standard X n _)⟩

theorem tip_eq (hm : ∀ n, (output X n).1 = P ++ cell d r n) (n j : Nat) :
    (tip X n j).1 = P ++ tipped d r n (j+1) := by
  change (rawStep _ _ _).take _ = _
  rw [raw_eq,raw_eq,hm,expand_cell,expand_cell,last_copy d r n (j+1),
    ← List.append_assoc,List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,
    tipped,List.append_assoc];rfl

theorem tip_extra (n j : Nat) : ∃ c, (tip X n j).1 = rawStep X n j ++ [c] := by
  obtain ⟨P,d,r,hm,_⟩ := route X
  rw [tip_eq X hm,raw_eq,hm,expand_cell,tipped,← List.append_assoc]
  exact ⟨_,rfl⟩

theorem tip_value : ∃ x, Rest x (readTerm X.1) ∧ Plain x ∧ ∀ n j, evaluate (tip X n j).1 =
    psi z (tower (succ (readTerm X.1)) (endValue (readTerm X.1) x n j) (n+1)) z := by
  obtain ⟨P,d,r,hm,hr⟩ := route X
  obtain ⟨x,hx,hv,hw⟩ := hr.wrap
  refine ⟨x,hx,hv,?_⟩
  intro n j
  have hp : Partial (readTerm X.1) n (endValue (readTerm X.1) x n j) := by
    refine ⟨?_,_,j,tip_seed X hx n,rfl⟩
    cases j with
    | zero => exact z_lt_psi _ _ _
    | succ j => rw [end_step];exact z_lt_psi _ _ _
  have ht := (tipped_read (d+(n+2)) r n j (readTerm X.1) x).finish n d rfl
  have hs := (tip X n j).2
  rw [tip_eq X hm,tipped_next] at hs ⊢
  exact ((hw _ _ _ ht).roots hs.1 (partial_gap X hp)).value hs.1 hs.2

theorem tip_bracket (hx : x ≤ a) (n j : Nat) :
    (match j with
      | 0 => z
      | i+1 => gamma a n i) < endValue a x n j ∧ endValue a x n j ≤ original a n j := by
  induction j with
  | zero =>
    refine ⟨z_lt_psi _ _ _,?_⟩
    exact le_psi_sub hx
  | succ j ih =>
    rw [end_step,next_original]
    constructor
    · change gamma a n j < _
      cases j with
      | zero => exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise ih.1 _⟩)
      | succ j =>
        rw [gamma_next]
        exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise ih.1 _⟩)
    rcases ih.2.eq_or_lt with he|he
    · rw [he];exact le_rfl
    exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise he _⟩)).le

theorem tip_bounds (n j : Nat) :
    evaluate (rawStep X n j) < evaluate (tip X n j).1 ∧
    evaluate (tip X n j).1 ≤ readTerm (exbOT.step (source X n) j).1 := by
  obtain ⟨x,hx,_,he⟩ := tip_value X
  rw [he,actual]
  obtain ⟨hl,hu⟩ := tip_bracket hx.le n j
  constructor
  · cases j with
    | zero => rw [raw_first,before];exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise hl (n+1)⟩)
    | succ j => rw [raw_eq,evaluated];exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise hl _⟩)
  rcases hu.eq_or_lt with e|h
  · rw [e];exact le_rfl
  exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise h _⟩)).le


theorem tip_peak (n j : Nat) : PeakPrefix (tip X n j).1 := by
  intro i hi
  obtain ⟨c,hc⟩ := tip_extra X n j
  rw [hc,List.length_append,List.length_singleton] at hi
  have hl : i ≤ (rawStep X n j).length := by omega
  apply lt_of_le_of_lt _ (tip_bounds X n j).1
  rw [hc,List.take_append_of_le_length hl]
  rcases hl.eq_or_lt with e|h
  · rw [e,List.take_length]
  exact (peak X n j i h).le

theorem tip_take (n j : Nat) :
    (rawStep X n (j+1)).take (tip X n j).1.length = (tip X n j).1 := by
  obtain ⟨c,he⟩ := tip_extra X n j
  have hi : (tip X n j).1.length = (rawStep X n j).length+1 := by rw [he,List.length_append];rfl
  rw [hi];rfl

theorem tip_found (n j : Nat) :
    Found (compareTerm (evaluate (tip X n j).1)) (tip X n j).1 := by
  have he := tip_take X n j
  rw [raw_eq] at he
  apply (tip_peak X n j).found he (by omega) (trace _ _).found (live_output _ _)
  · obtain ⟨c,hc⟩ := tip_extra X n j
    have hl : (output X (n+1)).1.length-1 ≤ (rawStep X n j).length := by
      rw [raw_eq]
      obtain ⟨Q,hq⟩ := expansion_prefix (output X (n+1)).1 (by omega : 1 ≤ j+1)
      rw [hq,expand_one,List.length_append,List.length_take];omega
    rw [hc,List.length_append,List.length_singleton];omega
  exact ((tip_bounds X n j).2.trans_lt (raw_between X n j).2).trans (drop _ _ _)

def Simple (X : exbE0.State) := X.1 = .nil ∨ Term.dom X.1 = Term.t1

theorem simple_next : Simple (next X) := .inr (dom_addT_t1 _)

theorem simple_hit (hs : Simple X) (n j : Nat) :
    Hit (exbOT.step (source X n) j) (tip X n j) := by
  obtain ⟨x,hx,_,he⟩ := tip_value X
  have hh : x = readTerm X.1 := by
    rcases hs with hn|hd
    · rw [hn] at hx ⊢
      exact le_antisymm hx.le (z_le _)
    obtain ⟨Y,hy,_⟩ := previous X hd
    apply hx.eq
    rw [show X.1 = (next Y).1 from hy,at_next,isSucc_succ]
  have ht := tip_found X n j
  rw [he,hh] at ht
  rw [Hit,actual];exact ht

theorem simple_closed (hs : Simple X) (n : Nat) :
    Locate.Closed (source X n) (output X (n+1)) := by
  constructor
  · rintro _ ⟨_,j,rfl⟩
    exact ⟨_,simple_hit X hs _ _⟩
  rintro _ ⟨_,j,rfl⟩
  exact step_hit _ _ _

#print axioms tip_bounds
#print axioms simple_hit
#print axioms simple_closed
end Ytosk.Inverse.Index.SuccTower
