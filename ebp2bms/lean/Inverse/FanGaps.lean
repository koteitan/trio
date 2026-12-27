import Inverse.FanCut
import Inverse.ClimbGaps

/-! # Immediate successors of the prefix (000)(111)(210) -/
namespace Ytosk.Inverse.Gaps
open T Forest Groups Markers
open Principal (standard)
open Witness (highM)
variable {P Q : Mat} {D : trio.State} {a b c : Nat × Nat × Nat}

theorem next_bound (hd : D.1 = P ++ c::Q) (hu : ¬ TRIO.collt a c)
    (hs : standard (P ++ [a])) (hn : (expand (P ++ [a]) 2).take (P.length+1) = P ++ [b])
    (he : c ≠ a) : ¬ TRIO.collt b c := by
  apply before_copy hs (by simp) _ hd hn
  rw [hd,TRIO.seqlex_append_cancel]
  left
  simp only [TRIO.collt] at hu ⊢
  replace he : ¬ (c.1 = a.1 ∧ c.2.1 = a.2.1 ∧ c.2.2 = a.2.2) := fun e => he (Prod.ext e.1 (Prod.ext e.2.1 e.2.2))
  omega

def AboveFan (c : Nat × Nat × Nat) (Q : Mat) :=
  (c = (2,0,0) ∧ Q ≠ []) ∨ c = (2,1,0) ∨ c = (3,0,0) ∨
  c = (3,1,0) ∨ c = (3,2,0) ∨ c = (3,2,1)

theorem above_fan (hd : D.1 = Beacon.summit.1 ++ c::Q)
    (hl : TRIO.seqlex Fan.summit.1 D.1)
    (hu : TRIO.seqlex D.1 [(0,0,0),(1,1,1),(2,1,1)]) : AboveFan c Q := by
  have hs : standard [(0,0,0),(1,1,1),(2,1,1)] := Locate.accepts_iff.mp (by decide)
  have h : ¬ TRIO.collt (3,2,1) c := before_copy hs (by decide) hu hd (k := 2) (by decide)
  change TRIO.seqlex (Beacon.summit.1 ++ [(2,0,0)]) D.1 at hl
  rw [hd,TRIO.seqlex_append_cancel] at hl
  by_cases he : c = (2,0,0)
  · exact .inl ⟨he,fun he' => by rw [he,he'] at hl;exact seqlex_irrefl _ hl⟩
  right
  have hh : TRIO.collt (2,0,0) c := hl.resolve_right (fun e => he e.1.symm)
  by_cases he321 : c = (3,2,1)
  · simp [he321]
  have h321 : ¬ TRIO.collt (3,2,0) c :=
    next_bound hd h (Locate.accepts_iff.mp (by decide)) (by decide) he321
  by_cases he320 : c = (3,2,0)
  · simp [he320]
  have h320 : ¬ TRIO.collt (3,1,0) c :=
    next_bound hd h321 (Locate.accepts_iff.mp (by decide)) (by decide) he320
  by_cases he310 : c = (3,1,0)
  · simp [he310]
  have h310 : ¬ TRIO.collt (3,0,0) c :=
    next_bound hd h320 (Locate.accepts_iff.mp (by decide)) (by decide) he310
  by_cases he300 : c = (3,0,0)
  · simp [he300]
  have h300 : ¬ TRIO.collt (2,1,0) c :=
    next_bound hd h310 (Locate.accepts_iff.mp (by decide)) (by decide) he300
  by_cases he210 : c = (2,1,0)
  · simp [he210]
  have h210 : ¬ TRIO.collt (2,0,0) c :=
    next_bound hd h300 (Locate.accepts_iff.mp (by decide)) (by decide) he210
  exact (h210 hh).elim

theorem complete_above_fan
    (low : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ P, High P → Higher P →
      ∀ c Q, D.1 = Badge.base P ++ c::Q → AboveTriple c Q → Snoc.Ready D.1)
    (high : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ k W, High (pack k W) → Higher (pack k W) →
      Gap D k W → Side D (pack k W) → Snoc.Ready D.1)
    (first : ∀ D : trio.State, Earlier D → Limit.Core D → TRIO.seqlex Fan.summit.1 D.1 →
      TRIO.seqlex D.1 [(0,0,0),(1,1,1),(2,1,1)] → ∀ c Q, D.1 = Beacon.summit.1 ++ c::Q → AboveFan c Q →
      Snoc.Ready D.1) : Complete := by
  apply complete_above_climb low high
  intro D ih hc hl hu Q hd
  by_cases he : TRIO.seqlex Fan.summit.1 D.1
  · cases Q with
    | nil =>
      rw [hd,List.append_nil] at he
      exact (seqlex_irrefl _ (TRIO.seqlex_trans he (show TRIO.seqlex Beacon.summit.1 Fan.summit.1 from Search.lex_iff.mp (by decide)))).elim
    | cons c Q => exact first D ih hc he hu c Q hd (above_fan hd he hu)
  apply Fan.full_range D hc _ he
  exact TRIO.seqlex_trans (show TRIO.seqlex highM.1 Climb.summit.1 from Search.lex_iff.mp (by decide)) hl

#print axioms complete_above_fan
end Ytosk.Inverse.Gaps
