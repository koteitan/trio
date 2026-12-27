import Inverse.WeakBlocks

/-! # Standardness at the end of the (110)(221)(220) interval -/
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

namespace Triple
open Blocks
open Copies (Prefix)
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)


def block : Mat := [(1,1,0),(2,2,1),(2,2,0)]

theorem first_three (hh : rank Fan.summit ≤ rank A) :
    2 < A.1.length ∧ 2 ≤ entry A.1 0 2 := by
  have hu := Criterion.not_lex hh
  change ¬ TRIO.seqlex A.1 [(0,0,0),(1,1,1),(2,1,0),(2,0,0)] at hu
  have h0 := Principal.head A
  have h1 := Upper.front hh
  generalize A.1 = M at hu h0 h1 ⊢
  match M with
  | [] => exact (hu (by simp [TRIO.seqlex])).elim
  | a::M =>
    change a = (0,0,0) at h0
    subst a
    cases M with
    | nil => exact (hu (.inr ⟨rfl,by simp [TRIO.seqlex]⟩)).elim
    | cons b M =>
      change b = (1,1,1) at h1
      subst b
      cases M with
      | nil => exact (hu (.inr ⟨rfl,.inr ⟨rfl,by simp [TRIO.seqlex]⟩⟩)).elim
      | cons c M =>
        refine ⟨by simp,?_⟩
        change 2 ≤ c.1
        by_contra! hl
        exact hu (.inr ⟨rfl,.inr ⟨rfl,.inl (Or.inl hl)⟩⟩)

theorem prev (h : Edge block A) : Upper.Boundary 1 A := by
  refine ⟨h.large,?_,h.above,le_rfl⟩
  intro Q hn hl hu
  apply h.clean Q hn hl
  apply TRIO.seqlex_trans hu
  rw [Upper.limit,diag,List.append_assoc,TRIO.seqlex_append_cancel]
  exact Search.lex_iff.mp (by decide)

def Good (c : Nat × Nat × Nat) := 3 ≤ c.1 ∨ (c.1 = 2 ∧ 2 ≤ c.2.1)

theorem third (h : Edge block A) (hi : i < A.1.length) (hc : col A.1 i = (1,1,0)) :
    col A.1 (i+1) = (2,2,1) ∧ i+2 < A.1.length ∧ Good (col A.1 (i+2)) := by
  obtain ⟨hu,k,hk,he⟩ := Upper.pair A.2 (prev h).clean hi hc
  have hz := ((sInvX_std' A.2.1).resolve_left A.2.2).z2 (i+1)
  rw [e2_of_col he] at hz
  obtain rfl : k = 1 := le_antisymm hz hk
  have hp : 0 < i := by
    by_contra! hn
    rw [show i = 0 by omega,Principal.head A] at hc;contradiction
  have hn := Blocks.drop h.clean hi hp
  have hd (j : Nat) (hj : j < A.1.length) :
      A.1.drop j = col A.1 j :: A.1.drop (j+1) := by
    rw [List.drop_eq_getElem_cons hj]
    simp [col,List.getD_eq_getElem?_getD,hj]
  rw [hd i hi,hc,hd (i+1) hu,he] at hn
  have ht : i+2 < A.1.length := by
    by_contra! hl
    rw [List.drop_eq_nil_of_le hl] at hn
    exact hn (Search.lex_iff.mp (by decide))
  refine ⟨he,ht,?_⟩
  rw [hd _ ht] at hn
  have hg : ¬ TRIO.collt (col A.1 (i+2)) (2,2,0) :=
    fun e => hn (.inr ⟨rfl,.inr ⟨rfl,.inl e⟩⟩)
  simp only [TRIO.collt] at hg
  unfold Good
  omega


theorem lower {c : Nat × Nat × Nat} (h : Good c) (hs : standard (Badge.ext P c)) :
    standard (Badge.limit P) := by
  obtain ⟨d,r,t⟩ := c
  rcases h with hd|⟨hd,hr⟩
  · exact Badge.last (Badge.low (Index.LinkFirst.down (by decide) hd hs))
  change d = 2 at hd
  subst d
  exact Levels.lower_index_all (by decide) (Index.LinkFirst.erase_mark (by decide) hs) hr

theorem standard_block (h : Edge block A) : standard (A.1 ++ block) := by
  obtain ⟨N,hs,he,hr⟩ := Replay.source A.2 h.large (Upper.front h.above)
  have hh : col N (A.1.length+1) = (2,2,1) ∧ A.1.length+2 < N.length ∧
      Good (col N (A.1.length+2)) := by
    rcases hr with ⟨hl,hv,hh,_⟩|⟨j,_,hj,hl,hv⟩
    · obtain ⟨ha,hb⟩ := first_three h.above
      exact ⟨hv,by omega,.inl (by
        change 3 ≤ entry N 0 _
        rw [hh 2 ha];omega)⟩
    have h0 := hv 0 (by omega)
    rw [Nat.add_zero,Nat.add_zero,← col_take _ (by omega : A.1.length < A.1.length+1),
      he,lastcol] at h0
    obtain ⟨hu,hk,hg⟩ := third h hj h0.symm
    exact ⟨(hv 1 (by omega)).trans hu,by omega,by rw [hv 2 (by omega)];exact hg⟩
  obtain ⟨hc,hi,hg⟩ := hh
  have ht : N.take (A.1.length+2) = Badge.base A.1 := by
    rw [(Sibling.extend hs he (by omega) hc).1]
    simp [diag,Badge.base,Badge.pair,Badge.marked]
  have hs' := lower hg (P := A.1) (Sibling.extend hs ht hi rfl).2
  simpa [Badge.limit,Badge.pair,Badge.marked,block] using hs'

theorem block_ok : Block block := by
  refine ⟨by decide,rfl,fun j hj hl => ?_⟩
  change j < 3 at hl
  interval_cases j <;> decide

theorem rule : Rule block Badge.apex := by
  refine ⟨block_ok,by decide,Search.lex_iff.mp (by decide),standard_block,?_⟩
  intro A b h s hl
  have he : A.1 ++ block = Badge.limit A.1 := by
    simp [Badge.limit,Badge.pair,Badge.marked,block]
  have hs : standard (Badge.limit A.1) := he ▸ standard_block h
  have hb := (show Badge.apex ≤ Upper.threshold by decide).trans (Upper.lower s h.above)
  have ht : Low.Large (Badge.limit A.1) Badge.apex := by
    unfold Low.Large
    rw [Marked.limit_raw s hl hs,summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact hl q hq
    rw [show q = part Badge.apex from List.mem_singleton.mp hq]
  have ha := (Blocks.large h.large block_ok).atomic
  rw [he] at ha ⊢
  exact ⟨app b (part Badge.apex),⟨ha,Marked.limit_tree s hl hb hs,
    fun q hq => (Low.part_le _).trans (ht q hq)⟩,ht⟩

theorem rank_iff : Complete ↔ ∀ A, Earlier A → Pending rule A → Correct A :=
  Blocks.rank_iff rule

theorem bounds_iff : Complete ↔ ∀ A, Earlier A → Pending rule A → Remaining.At A.1 :=
  Blocks.bounds_iff rule

#print axioms standard_block
#print axioms rank_iff
#print axioms bounds_iff
end Triple
end Ytosk.Inverse.Weak

