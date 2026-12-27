import Inverse.BandParts

/-! # Reading prefixes of all expansions at an internal digit -/
namespace Ytosk.Inverse.Locate
open T Forest
variable {M N : Mat} {c : Cursor} {i k : Nat}

theorem Visit.before (hv : Visit (compareTerm (evaluate M)) c M)
    (hc : c.Valid) (hl : Line k M) (hi : i ≤ M.length) (hs : c.size < i) :
    Visit (compareTerm (evaluate (M.take i))) c (M.take i) := by
  generalize he : evaluate M = y at hv
  induction hv with
  | @here c _ =>
    have h : i = c.pivot.length := by rw [hc.pivot_len] at hi ⊢;omega
    rw [h,List.take_length]
    exact .here (by simp [compareTerm])
  | @left c Q h hh _ ih =>
    apply Visit.left _ hh (ih (hc.left hh) hl hi hs he)
    have ht : evaluate (Q.take i) ≤ y := by
      rcases hi.eq_or_lt with rfl|h
      · rw [List.take_length,he]
      exact ((hl.inc h).trans_eq he).le
    rw [compareTerm] at h
    split at h
    · contradiction
    split at h
    · contradiction
    exact gt_test (ht.trans_lt (lt_of_le_of_ne (le_of_not_gt (by assumption)) (Ne.symm (by assumption))))
  | @right c Q _ hv ih =>
    have hh := prefix_eq hc.right.1 hv
    rw [hc.right.2] at hh
    change c.pivot = Q.take (c.size+1) at hh
    rcases (show c.size+1 ≤ i from hs).eq_or_lt with e|h
    · rw [← e,← hh]
      exact .here (by simp [compareTerm])
    exact .right (lt_test (by rw [hh];exact hl.lt h hi)) (ih hc.right.1 hl hi h he)

theorem Found.before (hf : Found (compareTerm (evaluate M)) M) (hl : Line k M) (i : Nat) :
    Found (compareTerm (evaluate (M.take i))) (M.take i) := by
  by_cases hi : i < M.length
  · cases i with
    | zero =>
      rw [List.take_zero]
      exact found_iff.mpr (.inl ⟨by simp [compareTerm],rfl⟩)
    | succ i =>
      rcases found_iff.mp hf with ⟨_,rfl⟩|⟨_,hv⟩
      · simp at hi
      exact found_iff.mpr (.inr ⟨lt_test (by simpa using hl.lt (Nat.succ_pos i) hi.le),
        hv.before Cursor.initial hl hi.le (Nat.succ_pos _)⟩)
  rwa [List.take_of_length_le (le_of_not_gt hi)]

end Ytosk.Inverse.Locate

namespace Ytosk.Inverse.Index
open T Groups Markers Forest Layers
open Third (offset span)
variable {M N P Q : Mat} {j i p n d k r : Nat} {L K : List (Mat × T)} {a b s x y : T}

open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Googology.Goals
open TrioSucc (sZ sR sI towerMatrix)
open Extension (next member member_dom)
variable (X : exbE0.State)

namespace Band
open Locate
open OmegaTower (hit_found)
variable {X} {A B : Mat}

theorem Along.line (h : Along A B s n P) (hs : Principal.standard (P ++ B)) :
    Line 0 (P ++ B) := by
  have read (i : Nat) (hi : 0 < i) (hl : i ≤ B.length) :
      ∃ x, evaluate ((A ++ B).take (A.length+i)) = F 0 x ∧
        evaluate (P ++ B.take i) = midway s x n ∧ evaluate P < midway s x n ∧
        Readable (P ++ B.take i) ∧ evaluate (P ++ B.take i) < top 0 := by
    obtain ⟨x,he,hr,hg,ht⟩ := h.parts i hi hl
    have hm : Principal.standard (P ++ B.take i) := by
      simpa only [List.take_append,List.take_of_length_le (Nat.le_add_right P.length i),
        Nat.add_sub_cancel_left] using Sibling.take (i := P.length+i) hs
    have hv := hr.value hm.1 hm.2
    rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,he]
    exact ⟨x,rfl,hv,hg,⟨hm,hv.symm ▸ hr⟩,hv.trans_lt ht⟩
  suffices ∀ i ≤ B.length, Line 0 (P ++ B.take i) by simpa using this _ le_rfl
  intro i hi
  induction i with
  | zero => simpa using h.base.line
  | succ i ih =>
    obtain ⟨x,he,hv,hg,hr,ht⟩ := read _ (Nat.succ_pos i) hi
    have hl : evaluate (P ++ B.take i) < evaluate (P ++ B.take (i+1)) := by
      rw [hv]
      cases i with
      | zero => simpa using hg
      | succ i =>
        obtain ⟨y,he',hv',_⟩ := read _ (Nat.succ_pos i) (by omega)
        have hh := h.old.lt (show A.length+(i+1) < A.length+(i+1+1) by omega) (by simp;omega)
        rw [he',he] at hh
        rw [hv']
        apply midway_lt
        exact lt_of_not_ge (fun h => hh.not_ge (h.elim (fun h => (F_lt _ h).le) (fun h => by rw [h])))
    rw [← List.take_append_getElem (show i < B.length from hi),← List.append_assoc] at hr hl ht ⊢
    exact March.snoc (ih (by omega)) hr hl ht

theorem Inside.line (h : Inside X) (n k : Nat) : Line 0 (expand (state X n).1 k) := by
  obtain ⟨A,B,_,_,_,he,ha⟩ := h.along n k
  rw [he]
  exact ha.line (he ▸ (show Principal.standard (expand (state X n).1 k) from (trio.step (state X n) k).2))


theorem Inside.top_line (h : Inside X) (n : Nat) : Line 0 (state X n).1 := by
  have hl := Extension.member_live X n
  have hn : (state X n).1 ≠ [] := by
    change live (state X n).1 at hl
    intro he;rw [he] at hl;exact hl rfl
  refine Line.add_last hn (h.line n 1) ⟨(state _ _).2,?_⟩ ?_ (h.drop n 1).2
  · rw [value]
    have hh := (tower_data (next X) X rfl (n+1)).2
    rw [step_value (next X) X rfl] at hh
    change Stack.Roots (Extension.translate _) _
    rw [Extension.on_member];exact hh
  rw [value]
  exact (term_upper (next X) X rfl _).trans (Index.line (next X)).bound

theorem Inside.found (h : Inside X) (n k i : Nat) :
    let P := (expand (state X n).1 k).take i
    Found (compareTerm (evaluate P)) P := by
  have hf : Found (compareTerm (evaluate (state X n).1)) (state X n).1 :=
    hit_found (Extension.member_hit X _)
  suffices Found (compareTerm (evaluate (expand (state X n).1 k))) (expand (state X n).1 k) from
    this.before (h.line n k) _
  by_cases hk : k ≤ 1
  · obtain ⟨L,he⟩ := expansion_prefix (state X n).1 hk
    have ht := hf.before (h.top_line n) ((expand (state X n).1 k).length)
    rw [expand_one] at he
    have hl := congrArg List.length he
    rw [List.length_take,List.length_append] at hl
    have he' : (state X n).1.take ((expand (state X n).1 k).length) = expand (state X n).1 k := by
      exact (show (((state X n).1.take ((state X n).1.length-1)).take ((expand (state X n).1 k).length)) = _ by
        rw [List.take_take,min_eq_left (by omega)]).symm.trans (by rw [he,List.take_left])
    rwa [he'] at ht
  have hv : live (state X n).1 := Extension.member_live X n
  have hh := Cursor.growth (state X n).2.1 hv (show 1 < k by omega)
  change (expand _ 1).length < _ at hh
  rw [expand_one,List.length_take,min_eq_left (by omega)] at hh
  exact OmegaTower.PeakPrefix.found (fun _ hi => (h.line n k).inc hi) List.take_length
    (by omega : 0 < k) hf hv hh (h.drop n k).2


theorem Inside.hit (h : Inside X) (n k : Nat) : ∃ a, Hit a (trio.step (state X n) k) := by
  rw [← roundTrip_iff,roundTrip,Bool.and_eq_true,decide_eq_true_eq,← found_bounded]
  refine ⟨(h.drop n k).1,?_⟩
  simpa only [List.take_length] using h.found n k (expand (state X n).1 k).length

#print axioms Inside.line
#print axioms Inside.found
#print axioms Inside.hit
end Band
end Ytosk.Inverse.Index
