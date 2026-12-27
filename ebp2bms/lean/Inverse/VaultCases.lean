import Inverse.VaultTransfer

/-! # Restricting possible first failures separately at each SRO height -/
namespace Ytosk.Inverse.Vault.Replay
open T Forest Graft Levels
open Principal (standard)
open Markers (A)
open Stack (Tree Roots)
variable {P M N : Mat} {k i : Nat} {x y b : T}

open BMRank (rank Correct)
open Googology Googology.Notation.ExBuchholz
open Term (exbOT exbOT_wf)
variable {D E : trio.State} {a : exbOT.State}
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

open Groups (pack stem Branches)
open Weak.Blocks (Pending)
open Grove.Peak (rule)

/-- Every 110 in the matrix forces a continuation. In the 320 case
there has to be another column of depth at least three. -/
def Follows (M : Mat) : Prop :=
  ∀ i, i < M.length → col M i = (1,1,0) →
    col M (i+1) = (2,2,1) ∧ i+2 < M.length ∧
    (col M (i+2) = (3,2,1) ∨
      col M (i+2) = (3,2,0) ∧ i+3 < M.length ∧ 3 ≤ entry M 0 (i+3))

theorem follows (hp : Pending rule D) : Follows D.1 := by
  intro i hi hc
  have h := Weak.Quad.End.before_five (Grove.Peak.prior_edge hp.1)
  obtain ⟨he,hl,hg⟩ := Weak.Stripe.third (Weak.Quad.prev h) hi hc
  refine ⟨he,hl,?_⟩
  have ht : D.1.take (i+2) = Badge.base (D.1.take i) := by
    rw [(Sibling.extend D.2 (Sibling.extend D.2 rfl hi hc).1 (by omega) he).1]
    simp [Badge.base,Badge.pair,Badge.marked]
  rcases Weak.Quad.cases_three hg (P:=D.1.take i) (Sibling.extend D.2 ht hl rfl).2 with h0|h1
  · exact .inr ⟨h0,Weak.Quad.fourth h hi hc h0⟩
  exact .inl h1

/-- The lower case starts after SRO[k]. The other cases lie between
a list of 211 groups at this height and the next sibling 211. -/
def Position (k : Nat) (D : trio.State) : Prop :=
  (0 < k ∧ Gaps.Between D (Snoc.first k).1 (1,1,1) ∧
    ∃ Q, D.1 = (Snoc.first k).1 ++ (1,1,0)::Q ∧ Q ≠ []) ∨
  ∃ W, Gaps.Gap D k W ∧
    ∃ c Q, D.1 = pack k W ++ c::Q ∧
      (c = (1,1,0) ∨ c = (1,1,1) ∨ c = (2,0,0) ∨ c = (2,1,0))

structure Candidate (k : Nat) (D : trio.State) : Prop where
  regular : Fixed.Regular D.1
  clean : Weak.Blocks.Clean Grove.Peak.band D.1
  follows : Follows D.1
  outside : ¬ Branches D
  place : Position k D

theorem cases_at (hp : Pending rule D) (ih : Earlier D)
    (hd : rank (Snoc.first k) < rank D) (hl : rank D < rank (A k)) :
    Correct D ∨ Candidate k D := by
  by_cases hb : Branches D
  · obtain ⟨j,W,he,hn,hj⟩ := hb
    exact .inl (BMRank.of_tree (Groups.all_ready he hn (Peel.lex.mpr hj) ih).1)
  have hr := hp.critical.1
  have hc : Limit.Core D := ⟨hr.atomic,TRIO.seqlex_trans (Search.lex_iff.mp
    (by decide : Search.lex Series.summit Fan.summit.1 = true)) hp.critical.2,hr.free,hr.final⟩
  have go : Position k D → Candidate k D := fun h => ⟨hr,hp.1.clean,follows hp,hb,h⟩
  rcases Gaps.gaps hb hl with low|⟨W,h⟩
  · have hk : 0 < k := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh] at low
      exact low (Gaps.above_zero hc)
    rcases TRIO.seqlex_total D.1 (stem k) with he|he|he
    · exact .inl (BMRank.of_tree (Strip.ready he hk ih).1)
    · have hs := Gaps.stem_state k
      rw [Gaps.stem_eq] at hs he
      have hh : Gaps.Between D (Snoc.first k).1 (1,1,1) := ⟨Peel.lex.mp hd,he,hs⟩
      exact .inr (go (.inl ⟨hk,hh,Gaps.only_low hc hh⟩))
    contradiction
  exact .inr (go (.inr ⟨W,h,Gaps.four hc h⟩))

#print axioms follows
#print axioms cases_at
end Ytosk.Inverse.Vault.Replay
