import Inverse.LocateCover

/-! # Prefixes of iterated expansions
A trace records the increasing prefix values only on streams used to
reach this matrix. It is closed under embedding a forest below (211). -/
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

theorem Line.take (h : Line k M) (n : Nat) : Line k (M.take n) := by
  constructor
  · intro i hi
    rw [List.length_take] at hi
    rw [List.take_take,min_eq_left (by omega)]
    exact h.read _ (by omega)
  · intro i hi
    rw [List.length_take] at hi
    rw [List.take_take,min_eq_left (by omega)]
    exact h.small _ (by omega)
  intro i hi
  rw [List.length_take] at hi
  rw [List.take_take,List.take_take,min_eq_left (by omega),min_eq_left (by omega)]
  exact h.step _ (by omega)

theorem Line.last (h : Line k M) : Readable M := by simpa using h.read _ le_rfl

theorem Line.bound (h : Line k M) : evaluate M < top k := by simpa using h.small _ le_rfl

theorem Line.inc (h : Line k M) (hi : i < M.length) : evaluate (M.take i) < evaluate M := by
  simpa using h.lt hi le_rfl

inductive Trace (k : Nat) : Mat → Prop
  | second (n : Nat) : Trace k (B k (n+1)).1
  | take {M : Mat} (h : Trace k M) (i : Nat) : Trace k (M.take i)
  | expandAt {P : Mat} (h : Trace k P) (hn : P ≠ []) (hl : live P) (n : Nat)
      (line : Line k (expand P (n+2)))
      (drop : evaluate (expand P (n+2)) < evaluate P) : Trace k (expand P (n+2))

namespace Trace

theorem line (h : Trace k M) : Line k M := by
  induction h with
  | second => exact second_line _ _
  | take _ _ ih => exact ih.take _
  | expandAt _ _ _ _ hl _ => exact hl

theorem initial (hi : i ≤ Markers.width k) : Trace k (Mlen i) := by
  have h := (second (k := k) 0).take i
  rwa [Markers.B_one,chunk,Mlen_take hi] at h

theorem atPrefix (h : Trace k M) (i : Nat) (hi : i ≤ M.length) :
    Found (compareTerm (evaluate (M.take i))) (M.take i) := by
  induction h generalizing i with
  | second => exact second_visit _ _ hi
  | take h j ih =>
    rw [List.length_take] at hi
    rw [List.take_take,min_eq_left (by omega)]
    exact ih _ (by omega)
  | @expandAt P h hn hl n hline hlt ih =>
    by_cases he : i ≤ P.length-1
    · rw [Cursor.keep (by omega : 1 ≤ n+2) (by rw [expand_one,List.length_take];omega),
        expand_one,List.take_take,min_eq_left he]
      exact ih i (by omega)
    have hp : Found (compareTerm (evaluate P)) P := by simpa using ih _ le_rfl
    refine enter_line hp ?_ ?_ (by omega) hline (by omega) hi
    · intro j hj
      rcases (show j ≤ P.length-1 by omega).eq_or_lt with hj'|hj'
      · exact .inr hj'
      exact .inl (h.line.lt hj' (by omega))
    rcases hi.eq_or_lt with rfl|hi
    · rwa [List.take_length]
    exact (hline.inc hi).trans hlt

theorem found (h : Trace k M) : Found (compareTerm (evaluate M)) M := by
  simpa using h.atPrefix _ le_rfl

theorem round (h : Trace k M) : roundTrip M = true := by
  rw [roundTrip,Bool.and_eq_true,decide_eq_true_eq,← found_bounded]
  exact ⟨h.line.last.values.ot,h.found⟩

theorem value (h : Trace k M) (hs : standard (push k M)) :
    evaluate (push k M) = F k (q (evaluate M)) :=
  (h.line.last.push_data h.line.bound hs.1 hs.2).2.2.1

theorem lift (h : Trace k M) : Trace k (push k M) := by
  induction h with
  | second n => rw [← Markers.B_succ];exact second _
  | take h i ih => rw [← push_take];exact ih.take _
  | @expandAt P h hn hl n hline hlt ih =>
    have hs := ih.line.last.std
    have hx := Third.push_step k (n+2) (Peel.move ⟨P,h.line.last.std⟩ hn hl)
    have hu : standard (push k (expand P (n+2))) := by
      rw [← hx];exact ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    have hy : push k P ≠ [] := List.length_pos_iff.mp (by rw [Continuity.len];unfold Markers.width;omega)
    have hv : live (push k P) := by
      intro hz
      rw [expand_zero_last hy hz] at hx
      have he := congrArg List.length hx
      simp only [List.length_take,Continuity.len] at he
      change min (Markers.width k + P.length - 1) _ = Markers.width k + (expand P (n+2)).length at he
      have hh := Cursor.growth h.line.last.std.1 hl (by omega : 1 < n+2)
      dsimp only at hh
      rw [expand_one,List.length_take] at hh
      have := List.length_pos_iff.mpr hn
      omega
    rw [← hx]
    apply expandAt ih hy hv n
    · rw [hx];exact hline.push_line hu
    rw [hx,h.value hs,(hline.last.push_data hline.bound hu.1 hu.2).2.2.1]
    exact Markers.F_lt _ (q_lt hline.last.values.ot h.line.last.values.ot hlt)

theorem mono (h : Trace k M) (le : k ≤ j) : Trace j M := by
  rcases le.eq_or_lt with rfl|le
  · exact h
  have hh : top k < top j := by
    rw [← Markers.eval_top,← Markers.eval_top,← whole,← whole]
    exact first_mono (show 1+3*(k+1) < 1+3*(j+1) by omega)
  have changeIndex {Q} (hl : Line k Q) : Line j Q :=
    ⟨hl.read,fun i hi => (hl.small i hi).trans hh,hl.step⟩
  induction h with
  | second n =>
    cases n with
    | zero =>
      rw [Markers.B_one];exact initial (by unfold Markers.width;omega)
    | succ n =>
      have ha : Trace j (A k).1 := by
        rw [← whole];exact initial (by unfold Markers.width;omega)
      apply expandAt ha
      · rw [Peel.upper];simp
      · change col (A k).1 _ ≠ _
        rw [Peel.upper]
        simp [col,List.getD_eq_getElem?_getD]
      · exact changeIndex (second_line k (n+1))
      rw [Markers.eval_top]
      exact (second_line k (n+1)).bound
  | take _ _ ih => exact ih.take _
  | expandAt _ hn hl n ls drop ih => exact expandAt ih hn hl n (changeIndex ls) drop

theorem run (h : Trace k M) :
    Locate.run (writeTerm (evaluate M)) (budget M.length) = some M := by
  rw [Locate.run,read_write]
  exact found_bounded.mp h.found

#print axioms mono
#print axioms round
#print axioms lift
end Trace
end Ytosk.Inverse.Locate
