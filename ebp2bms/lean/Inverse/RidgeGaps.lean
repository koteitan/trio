import Inverse.RidgeCut

/-! # The remaining gaps start strictly above (110)(221) -/
namespace Ytosk.Inverse.Gaps
open T Relation Forest Groups Markers
open BMRank (rank)
variable {P : Mat} {k : Nat} {W : List Mat} {D : trio.State}

theorem High.before (h : High P) (n : Nat) :
    TRIO.seqlex (P ++ Levels.stairs n) (Ridge.limit P) := by
  let B : trio.State := ⟨_,h.next⟩
  have hn : B.1 ≠ [] := (Ridge.limit_atomic h.base.seed.atomic).1
  rw [← Levels.stairs_eq]
  exact Peel.lex.mp (show rank (trio.step B n) < rank B from BMRank.decrease ⟨hn,n,rfl⟩)

theorem High.above (h : High P) (hc : Limit.Core D) (hl : Later D P) :
    Snoc.Ready D.1 ∨ ∃ c Q, D.1 = Ridge.limit P ++ c::Q := by
  have hp : TRIO.seqlex P (Ridge.limit P) := by
    simpa [Levels.stairs] using h.before 0
  rcases hl with ⟨n,_,hg,hh⟩|⟨Q,he⟩
  · have he : Levels.limit P = P ++ Levels.stairs 3 := by
      rw [Levels.limit,Woods.limit,Graft.diag,List.append_assoc,List.append_assoc]; rfl
    rw [he] at hg
    exact .inl (Ridge.range h D hc (TRIO.seqlex_trans
      (TRIO.seqlex_prefix (by decide : Levels.stairs 3 ≠ []) P) hg)
      (fun hv => hh (TRIO.seqlex_trans (h.before n) hv)))
  cases Q with
  | nil =>
    rw [List.append_nil] at he
    change D.1 = Ridge.limit P at he
    exact .inl (Ridge.range h D hc (he.symm ▸ hp) (by rw [he];exact seqlex_irrefl _))
  | cons a Q => exact .inr ⟨a,Q,he⟩

theorem complete_above_ridge
    (ridge : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ P, High P →
      ∀ c Q, D.1 = Ridge.limit P ++ c::Q → Snoc.Ready D.1)
    (side : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ k W, High (pack k W) →
      Gap D k W → Side D (pack k W) → Snoc.Ready D.1) : Complete := by
  apply complete_of_later _ side
  intro D ih hc P h hl
  rcases h.above hc hl with hr|⟨c,Q,he⟩
  · exact hr
  exact ridge D ih hc P h c Q he

#print axioms complete_above_ridge
end Ytosk.Inverse.Gaps
