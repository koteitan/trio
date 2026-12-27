import Inverse.ClimbCut

/-! # Remaining cases after the limit of the rising triples -/
namespace Ytosk.Inverse.Gaps
open T Forest Groups Markers
open Witness (highM)
variable {P Q : Mat} {D : trio.State} {c : Nat × Nat × Nat}

def AboveTriple (c : Nat × Nat × Nat) (Q : Mat) :=
  (c = (3,2,0) ∧ Q ≠ []) ∨ c = (3,2,1)

theorem above_triple (hs : Past c Q) (hd : D.1 = Badge.base P ++ c::Q)
    (hl : TRIO.seqlex (Alternating.limit P) D.1) : AboveTriple c Q := by
  rw [hd,Alternating.limit,Badge.ext,TRIO.seqlex_append_cancel] at hl
  rcases hs with ⟨rfl,_⟩|rfl|rfl
  · simp [TRIO.seqlex,TRIO.collt] at hl
  · exact .inl ⟨rfl,fun he => by rw [he] at hl;exact seqlex_irrefl _ hl⟩
  exact .inr rfl

theorem complete_above_climb
    (low : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ P, High P → Higher P →
      ∀ c Q, D.1 = Badge.base P ++ c::Q → AboveTriple c Q → Snoc.Ready D.1)
    (high : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ k W, High (pack k W) → Higher (pack k W) →
      Gap D k W → Side D (pack k W) → Snoc.Ready D.1)
    (first : ∀ D : trio.State, Earlier D → Limit.Core D → TRIO.seqlex Climb.summit.1 D.1 →
      TRIO.seqlex D.1 [(0,0,0),(1,1,1),(2,1,1)] → ∀ Q, D.1 = Beacon.summit.1 ++ Q →
      Snoc.Ready D.1) : Complete := by
  apply complete_above_pier
  · intro D ih hc P h hp c Q hd hu
    by_cases hl : TRIO.seqlex (Alternating.limit P) D.1
    · exact low D ih hc P h hp c Q hd (above_triple hu hd hl)
    apply Alternating.high_range h hp D hc _ hl
    rw [hd,Badge.base,List.append_assoc];exact TRIO.seqlex_prefix (by simp) _
  · exact high
  intro D ih hc hl hu Q hd
  by_cases he : TRIO.seqlex Climb.summit.1 D.1
  · exact first D ih hc he hu Q hd
  apply ClimbCut.full_range D hc _ he
  exact TRIO.seqlex_trans (show TRIO.seqlex highM.1 PierCut.summit.1 from Search.lex_iff.mp (by decide)) hl

#print axioms complete_above_climb
end Ytosk.Inverse.Gaps

