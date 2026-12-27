import Inverse.WeakQuad

/-! # The first four columns of a replay at a clean boundary -/
namespace Ytosk.Inverse.Weak
open T
variable {a b c d s y t p x u w : T}

open Relation Forest Graft
open Stack (Tree Roots)
open Limit (High Free)
variable {M P Q : Mat}


open Principal (standard)
variable {i j n r L d e : Nat}

open BMRank (rank Correct)
variable {A B D : trio.State}

namespace Quad
open Copies (Prefix)
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)
open Upper (threshold)
open Levels (Seat node)
variable {ρ : Valn}


open Blocks
open Sibling (Copy copy row)
variable {c : Nat × Nat × Nat}

theorem prev (h : Edge block A) : Edge Alternating.tailM A :=
  ⟨h.large,fun Q hn hl hu => h.clean Q hn hl (TRIO.seqlex_trans hu
    ((TRIO.seqlex_append_cancel _).mpr (Search.lex_iff.mp (by decide)))),h.above⟩

theorem next_col (hh : rank Fan.summit ≤ rank A) (hz : entry A.1 2 2 = 0) :
    3 < A.1.length ∧ 2 ≤ entry A.1 0 3 := by
  obtain ⟨hl,hd⟩ := Triple.first_three hh
  have h1 := Upper.front hh
  have hp : par A.1 0 2 = some 1 := by
    rw [par0_spec,e0_of_col h1]
    exact ⟨by decide,by omega,by intros;omega⟩
  have hi := (sInvX_std' A.2.1).resolve_left A.2.2
  have he := hi.r0p _ _ hp
  have hr := hi.loc.2.1 _ _ (e2_of_col h1) (mem_children_iff.mpr ⟨hl,hp⟩)
  rw [e0_of_col h1] at he
  rw [e1_of_col h1] at hr
  have ha := Stripe.first hh
  have hu := Criterion.not_lex hh
  change ¬ TRIO.seqlex A.1 [(0,0,0),(1,1,1),(2,1,0),(2,0,0)] at hu
  have h0 := Principal.head A
  generalize A.1 = M at hu h0 h1 he hr ha hl hz ⊢
  match M with
  | [] | [_] | [_,_] => simp at hl
  | a::b::c::M =>
    change a = (0,0,0) at h0
    change b = (1,1,1) at h1
    change c.1 = 2 at he
    change c.2.1 ≤ 1 at hr
    change 0 < c.2.1 at ha
    change c.2.2 = 0 at hz
    have hc : c = (2,1,0) := Prod.ext he (Prod.ext (show c.2.1 = 1 by omega) hz)
    cases M with
    | nil => exact (hu (.inr ⟨h0,.inr ⟨h1,.inr ⟨hc,by simp [TRIO.seqlex]⟩⟩⟩)).elim
    | cons d M =>
      refine ⟨by simp,?_⟩
      change 2 ≤ d.1
      by_contra! hn
      exact hu (.inr ⟨h0,.inr ⟨h1,.inr ⟨hc,.inl (by simp [TRIO.collt,hn])⟩⟩⟩)

theorem cases_three (h : Stripe.Good c) (hs : standard (Badge.ext P c)) :
    c = (3,2,0) ∨ c = (3,2,1) := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  obtain ⟨_,hb,he⟩ := Badge.pair_cols P c
  have hp : par (Badge.ext P c) 0 (Badge.base P).length = some (P.length+1) := by
    rw [par0_spec,e0_of_col hb,e0_of_col he,Badge.len]
    exact ⟨by omega,h.1,by intros;omega⟩
  have hh := hi.r0p _ _ hp
  have hr := hi.loc.2.1 _ _ (e2_of_col hb) (mem_children_iff.mpr ⟨by simp [Badge.ext],hp⟩)
  have hz := hi.z2 (Badge.base P).length
  rw [e0_of_col he,e0_of_col hb] at hh
  rw [e1_of_col he,e1_of_col hb] at hr
  rw [e2_of_col he] at hz
  have hd := h.2
  obtain ⟨a,b,c⟩ := c
  change a = 3 at hh
  change b ≤ 2 at hr
  change 2 ≤ b at hd
  change c ≤ 1 at hz
  simp only [Prod.mk.injEq]
  omega

theorem fourth (h : Edge block A) (hi : i < A.1.length) (hc : col A.1 i = (1,1,0))
    (hz : col A.1 (i+2) = (3,2,0)) : i+3 < A.1.length ∧ 3 ≤ entry A.1 0 (i+3) := by
  obtain ⟨he,hu,_⟩ := Stripe.third (prev h) hi hc
  have hp : 0 < i := by
    by_contra! hn
    rw [show i = 0 by omega,Principal.head A] at hc; contradiction
  have hn := Blocks.drop h.clean hi hp
  have hd (j : Nat) (hj : j < A.1.length) :
      A.1.drop j = col A.1 j :: A.1.drop (j+1) := by
    rw [List.drop_eq_getElem_cons hj]
    simp [col,List.getD_eq_getElem?_getD,hj]
  rw [hd i hi,hc,hd (i+1) (by omega),he,hd (i+2) hu,hz] at hn
  have hx : ¬ TRIO.seqlex (A.1.drop (i+3)) [(3,0,0)] :=
    fun e => hn (.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,e⟩⟩⟩)
  have hl : i+3 < A.1.length := by
    by_contra! hl
    rw [List.drop_eq_nil_of_le hl] at hx
    exact hx (by simp [TRIO.seqlex])
  rw [hd _ hl] at hx
  exact ⟨hl,le_of_not_gt fun e => hx (.inl (.inl e))⟩

theorem upgrade (hs : standard (Badge.ext P (3,2,1))) : standard (limit P) := by
  obtain ⟨ha,hb,he⟩ := Badge.pair_cols P (3,2,1)
  have hp : par (Badge.ext P (3,2,1)) 2 (Badge.base P).length = some P.length := by
    rw [Badge.len] at he
    rw [par,Badge.high_parent rfl rfl,Badge.len,climb,if_pos (by rw [e2_of_col ha,e2_of_col he];decide)]
  unfold Badge.ext at ha
  have hh : Copy (Badge.ext P (3,2,1)) (Badge.base P) P.length 2 1 :=
    copy (row _ _) hp (by decide) (by rw [e0_of_col ha];rfl) (by rw [e1_of_col ha];rfl)
  obtain ⟨hi,hc⟩ := hh.after (i:=1) (by rw [Badge.len];omega)
  rw [e0_of_col hb] at hc
  have ht := (Sibling.extend ⟨.exp 2 hs.1,expand_ne_SRO hs.1 _⟩ (hh.first hs ha).1 hi hc).2
  rw [form]
  exact Index.LinkFirst.down (by decide) (by decide) ht


theorem standard_block (h : Edge block A) : standard (limit A.1) := by
  obtain ⟨N,hs,he,hr⟩ := Replay.source A.2 h.large (Upper.front h.above)
  have hh : col N (A.1.length+1) = (2,2,1) ∧ A.1.length+2 < N.length ∧
      Stripe.Good (col N (A.1.length+2)) ∧
      (col N (A.1.length+2) = (3,2,0) →
       A.1.length+3 < N.length ∧ 3 ≤ entry N 0 (A.1.length+3)) := by
    rcases hr with ⟨hl,hv,hh,hr,hz⟩|⟨j,_,hj,hl,hv⟩
    · obtain ⟨ha,hb⟩ := Triple.first_three h.above
      refine ⟨hv,by omega,⟨?_,hr ha hb (Stripe.first h.above)⟩,?_⟩
      · change 3 ≤ entry N 0 _
        rw [hh 2 ha];omega
      intro hc
      obtain ⟨hi,hd⟩ := next_col h.above ((hz 2 ha).symm.trans (e2_of_col hc))
      rw [hh 3 hi];omega
    have h0 := hv 0 (by omega)
    rw [Nat.add_zero,Nat.add_zero,← col_take _ (by omega : A.1.length < A.1.length+1),
      he,lastcol] at h0
    obtain ⟨hu,hk,hg⟩ := Stripe.third (prev h) hj h0.symm
    refine ⟨(hv 1 (by omega)).trans hu,by omega,by rw [hv 2 (by omega)];exact hg,?_⟩
    intro hc
    rw [hv 2 (by omega)] at hc
    obtain ⟨hi,hd⟩ := fourth h hj h0.symm hc
    exact ⟨by omega,by rw [e0_of_col (hv 3 (by omega))];exact hd⟩
  obtain ⟨hc,hi,hg,h4⟩ := hh
  have ht : N.take (A.1.length+2) = Badge.base A.1 := by
    rw [(Sibling.extend hs he (by omega) hc).1]
    simp [diag,Badge.base,Badge.pair,Badge.marked]
  rcases cases_three hg (P := A.1) (Sibling.extend hs ht hi rfl).2 with hz|hz
  · obtain ⟨hl,hd⟩ := h4 hz
    have hv := (Sibling.extend hs (Sibling.extend hs ht hi hz).1 hl rfl).2
    rw [form]
    exact Index.LinkFirst.down (by decide) hd hv
  exact upgrade (Sibling.extend hs ht hi hz).2

theorem rule : Rule block threshold := by
  refine ⟨block_ok,le_rfl,Search.lex_iff.mp (by decide),standard_block,?_⟩
  intro A b h s hl
  have hs := standard_block h
  have ht : Low.Large (limit A.1) threshold := by
    unfold Low.Large
    rw [raw s hl hs,summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact hl q hq
    rw [show q = part threshold from List.mem_singleton.mp hq]
  exact ⟨app b (part threshold),⟨(Blocks.large h.large block_ok).atomic,
    tree h.large s (Upper.lower s h.above) hl hs,
    fun q hq => (Low.part_le _).trans (ht q hq)⟩,ht⟩

theorem rank_iff : Complete ↔ ∀ A, Earlier A → Pending rule A → Correct A :=
  Blocks.rank_iff rule

theorem bounds_iff : Complete ↔ ∀ A, Earlier A → Pending rule A → Remaining.At A.1 :=
  Blocks.bounds_iff rule

#print axioms standard_block
#print axioms rank_iff
#print axioms bounds_iff
end Quad
end Ytosk.Inverse.Weak
