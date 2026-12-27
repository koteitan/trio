import Inverse.ParadeCut

/-! # Restricting the unresolved branches by their first columns -/
namespace Ytosk.Inverse.Gaps
open T Forest Groups Markers Badge
open Principal (standard)
open Witness (highM)

def Further (D : trio.State) (P : Mat) : Prop :=
  ∃ a Q, D.1 = P ++ a::Q ∧
    ((a = (1,1,1) ∧ P ≠ highM.1) ∨ (a = (2,0,0) ∧ (P ≠ highM.1 ∨ Q ≠ [])) ∨ a = (2,1,0))

theorem complete_above_parade
    (low : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ P, High P →
      (2 < P.length ∧ col P 2 = (2,1,1)) →
      ∀ c Q, D.1 = base P ++ c::Q → Unresolved P c Q → Snoc.Ready D.1)
    (high : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ k W, High (pack k W) →
      Gap D k W → Further D (pack k W) → Snoc.Ready D.1) : Complete := by
  apply complete_above_badge
  · intro D ih hc P h hp c Q hd hu
    rcases hp with rfl|hp
    · apply Parade.full_range D hc
      · rw [hd,Badge.base,List.append_assoc];exact TRIO.seqlex_prefix (by simp) _
      rw [Parade.summit_eq,hd,Badge.base,List.append_assoc]
      change ¬ TRIO.seqlex (highM.1 ++ [(2,0,0)]) _
      rw [TRIO.seqlex_append_cancel]
      simp [pair,marked,TRIO.seqlex,TRIO.collt]
    exact low D ih hc P h hp c Q hd hu
  intro D ih hc k W h hg hs
  by_cases hl : TRIO.seqlex Parade.summit.1 D.1
  · apply high D ih hc k W h hg
    obtain ⟨a,Q,hd,hq⟩ := hs
    refine ⟨a,Q,hd,?_⟩
    rw [hd,Parade.summit_eq] at hl
    change TRIO.seqlex (highM.1 ++ [(2,0,0)]) _ at hl
    rcases hq with rfl|rfl|rfl
    · left
      refine ⟨rfl,fun he => ?_⟩
      rw [he,TRIO.seqlex_append_cancel] at hl
      simp [TRIO.seqlex,TRIO.collt] at hl
    · right; left
      refine ⟨rfl,or_iff_not_imp_left.mpr ?_⟩
      intro he hq
      rw [not_not.mp he,hq] at hl
      exact seqlex_irrefl _ hl
    exact .inr (.inr rfl)
  have he : pack k W = highM.1 := by
    rcases pack_prefix k W with he|⟨hn,hf⟩
    · exact he
    have hh : TRIO.seqlex Parade.summit.1 (pack k W) := by
      have hv : (pack k W).take 2 = highM.1 := by
        cases k with
        | zero => simp [pack,Groups.chain,show stem 0 = highM.1 by rfl,show highM.1 = [(0,0,0),(1,1,1)] by rfl]
        | succ k =>
          rw [pack,Groups.chain,List.take_append_of_le_length (by rw [stem_length];unfold width;omega)]
          rw [stem,Mlen,← List.map_take,List.take_range,min_eq_left (by unfold width;omega)];rfl
      have ht := List.take_append_drop 2 (pack k W)
      rw [hv] at ht
      have hx : (pack k W).drop 2 = (2,1,1)::(pack k W).drop 3 := by
        rw [List.drop_eq_getElem_cons hn]
        congr 1
        simpa [col,List.getD_eq_getElem?_getD,hn] using hf
      rw [hx] at ht
      rw [Parade.summit_eq,← ht]
      change TRIO.seqlex (highM.1 ++ [(2,0,0)]) _
      rw [TRIO.seqlex_append_cancel];exact .inl (by simp [TRIO.collt])
    exact (hl (TRIO.seqlex_trans hh hg.1.lower)).elim
  exact Parade.full_range D hc (he ▸ hg.1.lower) hl

#print axioms complete_above_parade
end Ytosk.Inverse.Gaps
