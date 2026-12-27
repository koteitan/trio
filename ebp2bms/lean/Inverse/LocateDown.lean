import Inverse.LocateTrace

/-! # Propagation through a certified interval and arbitrary embedding depth -/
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

theorem tree_line (h : Tree M x) (hl : x < top k) : Line k M := by
  let E := h.cut.last
  let Z (i : Nat) : trio.State := ⟨M.take i,Sibling.take E.2⟩
  have he (i : Nat) : h.cut.Inside (Z i) := by
    rw [inside_rank]
    exact Mountain.prefix_le (L := M.drop i) (List.take_append_drop i M).symm
  constructor
  · intro i _
    exact ⟨(Z i).2,(h.path E rfl (he i)).data.2.2⟩
  · intro i _
    exact (h.cut.upper (he i)).trans_lt (h.eval.trans_lt hl)
  intro i hi
  have ht : TRIO.seqlex (Z i).1 (Z (i+1)).1 := by
    change TRIO.seqlex (M.take i) (M.take (i+1))
    rw [List.take_add_one,List.getElem?_eq_getElem hi]
    exact TRIO.seqlex_prefix (by simp) _
  exact h.cut.smaller (he (i+1)) (BMRank.rank_lt_iff.mp (Peel.lex.mpr ht))
    (evaluate_val (Z _).2.1 (Z _).2.2) (evaluate_val (Z _).2.1 (Z _).2.2)

namespace Trace

theorem child (h : Trace k M) (ht : Tree M x) (hn : M ≠ []) (n : Nat) :
    Trace k (expand M n) := by
  by_cases hl : live M
  · cases n with
    | zero =>
      obtain ⟨L,he⟩ := expansion_prefix M (show 0 ≤ 1 by omega)
      rw [expand_one] at he
      simpa using (show Trace k (expand M 0 ++ L) from he ▸ h.take (M.length-1)).take (expand M 0).length
    | succ n =>
      cases n with
      | zero => rw [expand_one];exact h.take _
      | succ n =>
        have hh := ht.child hn (n+2)
        have hv := hh.2.trans_eq ht.eval.symm
        exact expandAt h hn hl n (tree_line hh.1 (hv.trans h.line.bound)) hv
  rw [expand_zero_last hn (not_not.mp hl)]
  exact h.take _

theorem down (h : Trace k D.1) (ht : Tree D.1 x) (hr : ReflTransGen trio.Rel E D) :
    Trace k E.1 := by
  induction hr generalizing x with
  | refl => exact h
  | @tail B C _ hr ih =>
    rcases hr with ⟨hn,n,rfl⟩
    exact ih (h.child ht hn n) (ht.child hn n).1

def nest (k : Nat) (n : Nat) (M : Mat) := (push k)^[n] M
def term (k : Nat) (n : Nat) (x : T) := (fun u => F k (q u))^[n] x

theorem nests (h : Trace k M) (n : Nat) :
    Trace k (nest k n M) ∧ evaluate (nest k n M) = term k n (evaluate M) := by
  induction n with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    have ht := ih.1.lift
    rw [nest,term,Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨ht,(ih.1.value ht.line.last.std).trans (congrArg (fun u => F k (q u)) ih.2)⟩

theorem nest_run (h : Trace k M) (n : Nat) :
    Locate.run (writeTerm (term k n (evaluate M))) (budget (nest k n M).length) =
    some (nest k n M) := by
  rw [← (h.nests n).2];exact (h.nests n).1.run

theorem nest_size (M : Mat) (k n : Nat) :
    (nest k n M).length = n * Markers.width k + M.length := by
  induction n with
  | zero => simp [nest]
  | succ n ih =>
    unfold nest at *
    rw [Function.iterate_succ_apply',Continuity.len,ih,Nat.succ_mul];omega

#print axioms down
#print axioms nest_run
end Trace
end Ytosk.Inverse.Locate
