import Inverse.WeakNested

/-! # Uniform certification up to (110)(221)(320) -/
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

namespace Stripe
open Blocks
open Copies (Prefix)
variable {R N S : Mat} {m k : Nat}
open Copies (Block)
open Low (part)


open Alternating (tailM apex)

theorem first (hh : rank Fan.summit ≤ rank A) : 0 < entry A.1 1 2 := by
  obtain ⟨_,hl⟩ := Triple.first_three hh
  have h1 := Upper.front hh
  have hp : par A.1 0 2 = some 1 := by
    rw [par0_spec,e0_of_col h1]
    exact ⟨by decide,by omega,by intros;omega⟩
  have he := ((sInvX_std' A.2.1).resolve_left A.2.2).r0p _ _ hp
  rw [e0_of_col h1] at he
  have hu := Criterion.not_lex hh
  change ¬ TRIO.seqlex A.1 [(0,0,0),(1,1,1),(2,1,0),(2,0,0)] at hu
  have h0 := Principal.head A
  generalize A.1 = M at hu h0 h1 he ⊢
  match M with
  | [] => contradiction
  | a::[] => contradiction
  | a::b::[] => contradiction
  | a::b::c::M =>
    change a = (0,0,0) at h0
    change b = (1,1,1) at h1
    change c.1 = 2 at he
    change 0 < c.2.1
    by_contra! hn
    exact hu (.inr ⟨h0,.inr ⟨h1,.inl (by simp only [TRIO.collt];omega)⟩⟩)

theorem prev (h : Edge tailM A) : Edge Triple.block A :=
  ⟨h.large,fun Q hn hl hu => h.clean Q hn hl (TRIO.seqlex_trans hu
    ((TRIO.seqlex_append_cancel _).mpr (Search.lex_iff.mp (by decide)))),h.above⟩

def Good (c : Nat × Nat × Nat) := 3 ≤ c.1 ∧ 2 ≤ c.2.1

theorem good {c : Nat × Nat × Nat} (hs : standard (Badge.ext P c)) (hl : 3 ≤ c.1)
    (hu : ¬ TRIO.collt c (3,2,0)) : Good c := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  obtain ⟨_,hb,he⟩ := Badge.pair_cols P c
  have hp : par (Badge.ext P c) 0 (Badge.base P).length = some (P.length+1) := by
    rw [par0_spec,e0_of_col hb,e0_of_col he,Badge.len]
    exact ⟨by omega,hl,by intros;omega⟩
  have hh := hi.r0p _ _ hp
  rw [e0_of_col he,e0_of_col hb] at hh
  simp only [TRIO.collt] at hu
  exact ⟨hl,by omega⟩

theorem third (h : Edge tailM A) (hi : i < A.1.length) (hc : col A.1 i = (1,1,0)) :
    col A.1 (i+1) = (2,2,1) ∧ i+2 < A.1.length ∧ Good (col A.1 (i+2)) := by
  obtain ⟨he,hu,_⟩ := Triple.third (prev h) hi hc
  have hp : 0 < i := by
    by_contra! hn
    rw [show i = 0 by omega,Principal.head A] at hc;contradiction
  have hn := Blocks.drop h.clean hi hp
  have hd (j : Nat) (hj : j < A.1.length) :
      A.1.drop j = col A.1 j :: A.1.drop (j+1) := by
    rw [List.drop_eq_getElem_cons hj]
    simp [col,List.getD_eq_getElem?_getD,hj]
  rw [hd i hi,hc,hd (i+1) (by omega),he,hd (i+2) hu] at hn
  have hg : ¬ TRIO.collt (col A.1 (i+2)) (3,2,0) :=
    fun e => hn (.inr ⟨rfl,.inr ⟨rfl,.inl e⟩⟩)
  have ht := (Sibling.extend A.2 rfl hi hc).1
  have hv := (Sibling.extend A.2 ht (by omega) he).1
  have hw : A.1.take (i+2) = Badge.base (A.1.take i) := by
    rw [hv];simp [Badge.base,Badge.pair,Badge.marked]
  exact ⟨he,hu,good (P := A.1.take i) (Sibling.extend A.2 hw hu rfl).2
    (by simp only [TRIO.collt] at hg;omega) hg⟩

theorem lower {c : Nat × Nat × Nat} (h : Good c) (hs : standard (Badge.ext P c)) :
    standard (Alternating.limit P) := by
  obtain ⟨d,r,t⟩ := c
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  obtain ⟨_,hb,he⟩ := Badge.pair_cols P (d,r,t)
  have hp : par (Badge.ext P (d,r,t)) 0 (Badge.base P).length = some (P.length+1) := by
    rw [par0_spec,e0_of_col hb,e0_of_col he,Badge.len]
    exact ⟨by omega,h.1,by intros;omega⟩
  have hh := hi.r0p _ _ hp
  rw [e0_of_col he,e0_of_col hb] at hh
  change d = 3 at hh
  subst d
  exact Levels.lower_index_all (by decide) (Index.LinkFirst.erase_mark (by decide) hs) h.2


theorem standard_block (h : Edge tailM A) : standard (A.1 ++ tailM) := by
  obtain ⟨N,hs,he,hr⟩ := Replay.source A.2 h.large (Upper.front h.above)
  have hh : col N (A.1.length+1) = (2,2,1) ∧ A.1.length+2 < N.length ∧
      Good (col N (A.1.length+2)) := by
    rcases hr with ⟨hl,hv,hh,hr,_⟩|⟨j,_,hj,hl,hv⟩
    · obtain ⟨ha,hb⟩ := Triple.first_three h.above
      exact ⟨hv,by omega,⟨by
        change 3 ≤ entry N 0 _
        rw [hh 2 ha];omega,hr ha hb (first h.above)⟩⟩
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
  rwa [← Alternating.form]

theorem block_ok : Block tailM := by
  refine ⟨by decide,rfl,fun j hj hl => ?_⟩
  change j < 3 at hl
  interval_cases j <;> decide

theorem rule : Rule tailM apex := by
  refine ⟨block_ok,by decide,Search.lex_iff.mp (by decide),standard_block,?_⟩
  intro A b h s hl
  have he : A.1 ++ tailM = Alternating.limit A.1 := by
    exact (Alternating.form _).symm
  have hs : standard (Alternating.limit A.1) := he ▸ standard_block h
  have hb := (show apex ≤ Upper.threshold by decide).trans (Upper.lower s h.above)
  have ht : Low.Large (Alternating.limit A.1) apex := by
    unfold Low.Large
    rw [Nest.raw s hl hs,summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact hl q hq
    rw [show q = part apex from List.mem_singleton.mp hq]
  have ha := (Blocks.large h.large block_ok).atomic
  rw [he] at ha ⊢
  exact ⟨app b (part apex),⟨ha,by
    have ht := Nest.tree s hl hb hs
    rw [Alternating.ceiling,Alternating.result,if_neg hb.not_gt] at ht
    exact ht,
    fun q hq => (Low.part_le _).trans (ht q hq)⟩,ht⟩

theorem rank_iff : Complete ↔ ∀ A, Earlier A → Pending rule A → Correct A :=
  Blocks.rank_iff rule

theorem bounds_iff : Complete ↔ ∀ A, Earlier A → Pending rule A → Remaining.At A.1 :=
  Blocks.bounds_iff rule


#print axioms standard_block
#print axioms rank_iff
#print axioms bounds_iff
end Stripe
end Ytosk.Inverse.Weak
