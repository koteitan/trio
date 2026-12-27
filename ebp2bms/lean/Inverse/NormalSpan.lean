import Inverse.NormalDiagonal

/-! # Locating the copy boundary by the row-zero ancestors of the final column -/
namespace Ytosk.Inverse.Normal
open T Levels Forest
open Groups (liftBy lift_shift)
variable {a x y v b w u t : T} {r k d e i n : Nat} {A B C L R M N : Mat} {H : T → T}

theorem parent_zero (h : Full (d+1) L x) (he : N.take (A ++ (d,r+1,0)::L).length =
    A ++ (d,r+1,0)::L) (hd : entry N 0 (A ++ (d,r+1,0)::L).length = d+1) :
    par N 0 (A ++ (d,r+1,0)::L).length = some A.length ∧
    entry N 1 A.length = r+1 := by
  have hc : col N A.length = (d,r+1,0) := by
    rw [← col_take _ (by simp : A.length < (A ++ (d,r+1,0)::L).length),he]
    exact Blocks.col_right _ ((d,r+1,0)::L) 0
  refine ⟨?_,e1_of_col hc⟩
  rw [par0_spec,hd,e0_of_col hc]
  refine ⟨by simp,by omega,?_⟩
  intro j hj hj'
  rw [← entry_take _ _ hj',he]
  rw [← List.singleton_append,← List.append_assoc] at hj' ⊢
  exact h.word.bound _ (by simp; omega) hj'

theorem climb_span (h : Span k d C e H)
    (he : N.take (B++C).length = B++C) (hd : entry N 0 (B++C).length = e)
    (hn : (B++C).length < n) :
    climb (par N 0) (fun q => decide (entry N 1 q < k+2)) n (par N 0 (B++C).length) =
      some B.length := by
  induction h generalizing n with
  | start hf =>
    obtain ⟨hp,hh⟩ := parent_zero hf he hd
    cases n with
    | zero => omega
    | succ n => rw [hp,climb,if_pos (by simp [hh])]
  | @step r e C L x H h hl hf ih =>
    rw [← List.append_assoc] at he hd hn ⊢
    obtain ⟨hp,hh⟩ := parent_zero hf he hd
    cases n with
    | zero => omega
    | succ n =>
      rw [hp,climb,if_neg (by rw [decide_eq_true_eq,hh];omega)]
      have hc : col N (B++C).length = (e,r+1,0) := by
        rw [← col_take _ (by simp : (B++C).length < ((B++C) ++ (e,r+1,0)::L).length),he]
        exact Blocks.col_right _ ((e,r+1,0)::L) 0
      exact ih (front he) (e0_of_col hc) (by simp at hn ⊢;omega)

theorem span_parent (h : Span k d C e H) (B : Mat) :
    par (B ++ C ++ [(e,k+2,0)]) 1 (B++C).length = some B.length := by
  have hc : col (B ++ C ++ [(e,k+2,0)]) (B++C).length = (e,k+2,0) :=
    Blocks.col_right _ [(e,k+2,0)] 0
  rw [par,e1_of_col hc]
  exact climb_span h List.take_left (e0_of_col hc) (Nat.lt_succ_self _)

theorem Branch.extend (h : Branch (k+1) a i A e y)
    (g : ∀ {L : Mat} {x : T}, Full i L x → ∃ H, Span k d (B++L) i H) :
    ∃ H, Span k d (B++A) e H := by
  induction h generalizing B with
  | leaf hp _ =>
    obtain ⟨_,hw⟩ := hp.positive
    exact g hw
  | @up a x b y i e r L R hp _ hl hf ih =>
    obtain ⟨_,hw⟩ := hp.positive
    obtain ⟨_,hh⟩ := g hw
    have hr : k < r := by
      by_contra! hn
      exact hl.not_ge (Strip.mono.monotone (by omega))
    rw [← List.append_assoc,← List.singleton_append,← List.append_assoc]
    apply ih
    intro M v hv
    rw [List.append_assoc,List.singleton_append]
    exact ⟨_,hh.step hr hv⟩

theorem Branch.expand (h : Branch (k+1) (idx k) (d+1) A e y) (P : Mat) (n : Nat) :
    Ytosk.expand (P ++ block k d (A ++ [(e,k+2,0)])) n =
      P ++ repetition k d e A n := by
  obtain ⟨H,hH⟩ := h.extend (B := [(d,k+1,0)]) (d := d) (fun hl => ⟨_,.start hl⟩)
  rw [show block k d (A ++ [(e,k+2,0)]) = ([(d,k+1,0)] ++ A) ++ [(e,k+2,0)] from rfl,
    ← List.append_assoc]
  exact expand_span hH P (span_parent hH P) n

#print axioms Branch.expand
end Ytosk.Inverse.Normal
