import Inverse.LocateExamples

/-! # All prefixes of all direct expansions of SRO -/
namespace Ytosk.Inverse.Locate
open T Forest Relation
open Principal (standard)
open Googology Googology.Notation.ExBuchholz
open Googology.Trans.BMS Googology.Trans.BMS.TrioCofinal
open Term (exbOT exbOT_wf)
variable {P Q M N : Mat} {a b : exbOT.State} {D E : trio.State} {i j n k : Nat}
open Markers (A B top seq F width chunk)
variable {c : Cursor} {f : Test}

theorem whole (k : Nat) : Mlen (1+3*(k+1)) = (A k).1 := (expand_SRO_eq _).symm
theorem stem (k : Nat) : Mlen (1+3*k+1) = Groups.stem k := by
  rw [Strip.stem_eq,Strip.span];congr 1;omega
theorem block (k : Nat) : Mlen (1+3*k+2) = (B k 1).1 := by
  rw [Markers.B_one,chunk,Markers.width];congr 1;omega

theorem before_stem (k : Nat) : evaluate (Mlen (1+3*k)) < F k wT := by
  cases k with
  | zero => decide
  | succ k =>
    rw [whole,Markers.eval_top]
    exact Markers.F_lt (k+1) (show one < wT by decide)

theorem first_ot (k : Nat) :
    isOT (evaluate (Mlen k)) = true ∧ evaluate (Mlen k) < evaluate (Mlen (k+1)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : ∃ j, k = 3*j ∨ k = 3*j+1 ∨ k = 3*j+2 := ⟨k/3,by omega⟩
    obtain ⟨j,hj⟩ := h
    rcases hj with rfl|rfl|rfl
    · rw [show 3*j+1 = 1+3*j by omega,stem,(Strip.stem_data _).2.2]
      refine ⟨?_,before_stem j⟩
      cases j with
      | zero => decide
      | succ j => rw [whole,Markers.eval_top];exact Markers.top_ot _
    · rw [show 3*j+1+1 = 1+3*j+1 by omega,show 1+3*j+1+1 = 1+3*j+2 by omega,
        stem,block,(Strip.stem_data _).2.2,Markers.value]
      exact ⟨Strip.hot _,Markers.F_lt j (show wT < w2 by decide)⟩
    rw [show 3*j+2+1 = 1+3*j+2 by omega,show 1+3*j+2+1 = 1+3*(j+1) by omega,
      block,whole,Markers.value,Markers.eval_top]
    exact ⟨(Markers.seq_ot _ _).1,Markers.seq_lt_top _ _⟩

theorem first_mono : StrictMono (fun k => evaluate (Mlen k)) :=
  strictMono_nat_of_lt_succ (fun k => (first_ot k).2)

theorem first_pivot (hc : c.Valid) (he : c.top = SRO) : c.pivot = Mlen (c.size+1) := by
  have hl := hc.room
  rw [Cursor.stream,he,expand_SRO_length] at hl
  rw [Cursor.pivot,Cursor.stream,he,expand_SRO_eq,Mlen_take (by omega)]

theorem chain {c : Cursor} (hc : c.Valid) (he : c.top = SRO)
    (hn : c.size < k) (hf : ∀ i, 0 < i → i < k → f (Mlen i) = .lt)
    (finish : ∀ C : Cursor, C.Valid → C.top = SRO → C.size+1 = k → Visit f C M) :
    Visit f c M := by
  rcases (show c.size+1 ≤ k from hn).eq_or_lt with hx|hx
  · exact finish _ hc he hx
  exact .right (by rw [first_pivot hc he];exact hf _ (by omega) hx)
    (chain hc.right.1 he hx hf finish)
termination_by k-c.size
decreasing_by change k-(c.size+1) < _;omega

theorem first_visit (k : Nat) : Found (compareTerm (evaluate (Mlen k))) (Mlen k) := by
  apply found_iff.mpr
  cases k with
  | zero => exact .inl ⟨rfl,rfl⟩
  | succ k =>
    have h (i : Nat) (hi : i < k+1) : compareTerm (evaluate (Mlen (k+1))) (Mlen i) = .lt := by
      have hl := first_mono hi
      dsimp only at hl
      rw [compareTerm,if_neg hl.ne,if_pos hl]
    refine .inr ⟨h 0 (by omega),chain Cursor.initial rfl (Nat.zero_lt_succ k) (fun i _ hi => h i hi) ?_⟩
    intro C hc he hn
    have hx : C.pivot = Mlen (k+1) := by rw [first_pivot hc he,hn]
    rw [← hx]
    exact .here (by simp [compareTerm])

theorem first_roundTrip (k : Nat) : roundTrip (Mlen k) = true := by
  rw [roundTrip,Bool.and_eq_true,decide_eq_true_eq,← found_bounded]
  exact ⟨(first_ot k).1,first_visit k⟩

theorem marker (k : Nat) : Hit (Common.marker k) (A k) := by
  have hh := first_visit (1+3*(k+1))
  rw [whole,val_unique (evaluate_val (A k).2.1 (A k).2.2) (Common.marker_val k)] at hh
  exact hh

#print axioms first_roundTrip
#print axioms marker
end Ytosk.Inverse.Locate
