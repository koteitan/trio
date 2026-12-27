import Inverse.SuccSeed

/-! # All matrix expansions of successor towers are found by prefix search -/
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

theorem trace (n : Nat) : Trace 0 (output X n).1 := by
  change Trace 0 (Extension.translate (member (next X) n).1)
  rw [Extension.on_member,TrioSucc.towerMatrix_pz (base_gt X) (next_flag X),
    ← show (next (next X)).1 = (next X).1.addT Term.t1 from rfl,← mapped]
  exact double_trace _ _ rfl (base_gt X) (next_flag X) _

theorem live_output (n : Nat) : live (output X (n+1)).1 :=
  Extension.member_live _ _

theorem raw_standard (n i : Nat) : Principal.standard (rawStep X n i) := by
  rw [raw_eq];exact (trio.step (output X (n+1)) (i+1)).2

theorem raw_shape {P : Mat} (hm : ∀ n, (output X n).1 = P ++ cell d r n) (n j : Nat) :
    rawStep X n j = (P ++ cell d r n) ++ train (d+(n+2)) r n j := by
  rw [raw_eq,hm,expand_cell,train_next,List.append_assoc]

theorem raw_first (n : Nat) : rawStep X n 0 = (output X n).1 := by
  rw [raw_eq];exact congrArg Subtype.val (first X n)

theorem peak (n j : Nat) : PeakPrefix (rawStep X n j) := by
  obtain ⟨P,d,r,hm,hr⟩ := route X
  intro i hi
  by_cases h : i ≤ (output X n).1.length
  · have he : (rawStep X n j).take i = (output X n).1.take i := by
      rw [raw_shape X hm,← hm,List.take_append_of_le_length h]
    rw [he]
    rcases h.eq_or_lt with h|h
    · rw [h,List.take_length,← raw_first]
      apply strict X n
      by_contra! he
      rw [show j = 0 by omega,raw_first] at hi;omega
    exact ((trace X n).line.inc h).trans_le (by rw [← raw_first];exact (strict X n).monotone (Nat.zero_le _))
  cases j with
  | zero => rw [raw_first] at hi;omega
  | succ j =>
    have ht := raw_standard X n (j+1)
    have hs := Sibling.take (i := i) ht
    rw [raw_shape X hm,List.length_append] at hi
    rw [hm] at h
    obtain ⟨x,hx,_,hw⟩ := hr.wrap
    obtain ⟨y,hy,hp,_,hl⟩ := portion X hx
      (show 0 < i-(P++cell d r n).length by omega)
      (show i-(P++cell d r n).length ≤ (train (d+(n+2)) r n (j+1)).length by omega)
    have he : (rawStep X n (j+1)).take i =
        P ++ (cell d r n ++ (train (d+(n+2)) r n (j+1)).take (i-(P++cell d r n).length)) := by
      rw [raw_shape X hm,List.take_append,List.take_of_length_le (by omega),List.append_assoc]
    rw [he] at hs ⊢
    have hh := (hw _ _ _ (hy.finish n d rfl)).roots hs.1 (partial_gap X hp)
    rw [hh.value hs.1 hs.2,raw_eq,evaluated]
    exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,tower_rise (hl (by omega)) (n+1)⟩)

theorem drop (n i : Nat) : evaluate (rawStep X n i) < evaluate (output X (n+1)).1 := by
  cases i with
  | zero => rw [raw_first,before,before];exact term_lt _ _
  | succ i => rw [raw_eq,evaluated,before];exact (bounds X n i).2

theorem step_hit (n j : Nat) : ∃ a, Hit a (trio.step (output X (n+1)) j) := by
  cases j with
  | zero =>
    obtain ⟨Q,he⟩ := expansion_prefix (output X (n+1)).1 (show 0 ≤ 1 by omega)
    have h : Trace 0 (trio.step (output X (n+1)) 0).1 := by
      change Trace 0 (expand _ _)
      rw [expand_one] at he
      exact Trace.earlier (he ▸ (trace X (n+1)).take _ : Trace 0 (expand _ 0 ++ Q))
    exact roundTrip_iff.mp h.round
  | succ j =>
    apply roundTrip_iff.mp
    rw [roundTrip,Bool.and_eq_true,decide_eq_true_eq,← found_bounded]
    change isOT (evaluate (expand _ _)) = true ∧ Found (compareTerm (evaluate (expand _ _))) (expand _ _)
    rw [← raw_eq]
    refine ⟨raw_ot X _ _,?_⟩
    cases j with
    | zero => rw [raw_first];exact (trace _ _).found
    | succ j =>
      apply (peak X n (j+1)).found (M := (output X (n+1)).1) (j := j+2) _ (by omega)
        (trace _ _).found (live_output _ _) _ (drop _ _ _)
      · rw [raw_eq,List.take_length]
      rw [raw_eq]
      have hl := Cursor.growth (output X (n+1)).2.1 (live_output X n) (by omega : 1 < j+2)
      simpa [expand_one] using hl

#print axioms peak
#print axioms step_hit
end Ytosk.Inverse.Index.SuccTower
