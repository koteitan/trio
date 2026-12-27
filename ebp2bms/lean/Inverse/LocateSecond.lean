import Inverse.LocatePush

/-! # The inverse at all prefixes of every second expansion -/
namespace Ytosk.Inverse.Locate
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}
open Markers (A B top seq F width chunk push)
open Continuity Stack
variable {x : T} {ρ : Valn}
variable {c : Cursor} {f : Test}

theorem lt_test (h : evaluate M < x) : compareTerm x M = .lt := by
  rw [compareTerm,if_neg h.ne,if_pos h]

theorem gt_test (h : x < evaluate M) : compareTerm x M = .gt := by
  rw [compareTerm,if_neg h.ne',if_neg h.not_gt]

theorem prefix_eq (hc : c.Valid) (h : Visit f c M) : c.lower = M.take c.size := by
  have hs := h.spec hc
  obtain ⟨a,Q,ha⟩ := Between.prefix ⟨hs.2.2.1,hs.2.2.2⟩ hc hs.1
  have hl : c.lower.length = c.size := by rw [Cursor.lower,List.length_take,min_eq_left hc.room.le]
  rw [ha,← hl,List.take_left]

theorem branch (h : Visit (compareTerm (evaluate M)) c M) (hc : c.Valid)
    (hl : ∀ i, i < M.length → evaluate (M.take i) < x)
    (hu : x < evaluate M) (hm : live M)
    (next : ∀ d : Cursor, d.Valid → d.top = M → d.size = M.length-1 → Visit (compareTerm x) d N) :
    Visit (compareTerm x) c N := by
  generalize he : evaluate M = y at h
  induction h with
  | @here c h =>
    refine .left (gt_test hu) hm (next _ (hc.left hm) rfl ?_)
    rw [hc.pivot_len];rfl
  | @left c Q h hh _ ih =>
    apply Visit.left _ hh (ih (hc.left hh) hl hu hm next he)
    rw [compareTerm] at h
    split at h
    · contradiction
    split at h
    · contradiction
    exact gt_test (hu.trans_le (he.trans_le (le_of_not_gt (by assumption))))
  | @right c Q _ hv ih =>
    apply Visit.right _ (ih hc.right.1 hl hu hm next he)
    rw [← hc.right.2,prefix_eq hc.right.1 hv]
    exact lt_test (hl _ (hv.length hc.right.1))

theorem enter (h : Found (compareTerm (evaluate M)) M)
    (hl : ∀ i, i < M.length → evaluate (M.take i) < x)
    (hu : x < evaluate M) (hm : live M)
    (next : ∀ d : Cursor, d.Valid → d.top = M → d.size = M.length-1 → Visit (compareTerm x) d N) :
    Found (compareTerm x) N := by
  have hn : 0 < M.length := List.length_pos_iff.mpr (by intro e;subst M;exact hm rfl)
  rcases found_iff.mp h with ⟨_,he⟩|⟨_,hv⟩
  · rw [he] at hn;contradiction
  exact found_iff.mpr (.inr ⟨lt_test (by simpa using hl 0 hn), branch hv Cursor.initial hl hu hm next⟩)

theorem stream_eq (hc : c.Valid) (he : c.top = M) (hi : c.size < (expand M n).length) :
    c.pivot = (expand M n).take (c.size+1) := by
  unfold Cursor.pivot Cursor.stream
  rw [he]
  rcases le_total c.copies n with h|h
  · exact (Cursor.keep h (by rw [← he];exact hc.room)).symm
  exact Cursor.keep h hi

theorem cross {c : Cursor} (hc : c.Valid) (he : c.top = P) (h : Line k (expand P n))
    (hl : c.size < i) (hi : i ≤ (expand P n).length) :
    Visit (compareTerm (evaluate ((expand P n).take i))) c ((expand P n).take i) := by
  have hx := stream_eq hc he (hl.trans_le hi)
  rcases (show c.size+1 ≤ i from hl).eq_or_lt with hh|hh
  · rw [← hh,← hx];exact .here (by simp [compareTerm])
  exact .right (lt_test (by rw [hx];exact h.lt hh hi)) (cross hc.right.1 he h hh hi)
termination_by i-c.size
decreasing_by change i-(c.size+1) < _;omega

theorem enter_line (hp : Found (compareTerm (evaluate P)) P)
    (hs : ∀ j, j < P.length → evaluate (P.take j) < evaluate (P.take (P.length-1)) ∨
      j = P.length-1)
    (hu : evaluate ((expand P n).take i) < evaluate P) (hn : 1 ≤ n) (h : Line k (expand P n))
    (hl : P.length-1 < i) (hi : i ≤ (expand P n).length) :
    Found (compareTerm (evaluate ((expand P n).take i))) ((expand P n).take i) := by
  have hm : live P := by
    intro hz
    have he : P ≠ [] := by rintro rfl;exact (by simp [expand] at hi;omega)
    rw [expand_zero_last he hz,List.length_take] at hi;omega
  refine enter hp ?_ hu hm
    (fun d hd he hs => cross hd he h (by omega) hi)
  intro j hj
  have he : (expand P n).take (P.length-1) = P.take (P.length-1) := by
    rw [Cursor.keep hn (by rw [expand_one,List.length_take];omega),expand_one,List.take_take,min_self]
  have hh := h.lt hl hi
  rw [he] at hh
  rcases hs j hj with ht|ht
  · exact ht.trans hh
  rw [ht];exact hh


set_option maxHeartbeats 600000 in
theorem second_visit (k n : Nat) (hi : i ≤ (B k (n+1)).1.length) :
    Found (compareTerm (evaluate ((B k (n+1)).1.take i))) ((B k (n+1)).1.take i) := by
  by_cases hl : i ≤ Markers.width k
  · have he : (B k (n+1)).1.take i = Mlen i := by
      change (expand (A k).1 (n+1)).take i = _
      have ht : expand (A k).1 1 = chunk k := Markers.B_one k
      rw [Cursor.keep (show 1 ≤ n+1 by omega) (by rw [ht,chunk,Mlen_length];exact hl),
        ht,chunk,Mlen_take hl]
    rw [he];exact first_visit i
  have hv := first_visit (1+3*(k+1))
  rw [whole] at hv
  refine enter_line (P := (A k).1) (n := n+1) (i := i) (k := k) hv ?_ ?_ (show 1 ≤ n+1 by omega) (second_line k n) ?_ hi
  · rw [← whole,Mlen_length]
    intro j hj
    rw [Mlen_take hj.le,Mlen_take (by omega)]
    rcases (show j ≤ 1+3*(k+1)-1 by omega).eq_or_lt with he|he
    · exact .inr he
    exact .inl (first_mono he)
  · rw [Markers.eval_top];exact (second_line k n).small i hi
  rw [← whole,Mlen_length];unfold Markers.width at hl;omega

theorem second_roundTrip (k n i : Nat) : roundTrip ((B k n).1.take i) = true := by
  cases n with
  | zero => rw [Markers.B_zero,List.take_nil];exact first_roundTrip 0
  | succ n =>
    have h : ∀ j, j ≤ (B k (n+1)).1.length → roundTrip ((B k (n+1)).1.take j) = true := by
      intro j hj
      rw [roundTrip,Bool.and_eq_true,decide_eq_true_eq,← found_bounded]
      exact ⟨((second_line k n).read j hj).values.ot,second_visit k n hj⟩
    rcases le_total i (B k (n+1)).1.length with hl|hl
    · exact h i hl
    rw [List.take_of_length_le hl]
    simpa using h _ le_rfl

theorem second (k n : Nat) : ∃ a : exbOT.State, Hit a (B k n) := by
  apply roundTrip_iff.mp
  simpa using second_roundTrip k n (B k n).1.length

#print axioms enter_line
#print axioms second_roundTrip
#print axioms second
end Ytosk.Inverse.Locate
