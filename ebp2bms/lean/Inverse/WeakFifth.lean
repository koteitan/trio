import Inverse.WeakReplayRows

/-! # Recovering the fifth column from a higher candidate -/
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


namespace End
open Low (Large)
open Sibling (Copy copy row)
open Blocks (Edge)
variable {c : Nat × Nat × Nat}

theorem before_five (h : Edge band A) : Edge block A :=
  ⟨h.large,fun Q hn hl hu => h.clean Q hn hl (TRIO.seqlex_trans hu
    ((TRIO.seqlex_append_cancel _).mpr (Search.lex_iff.mp (by decide)))),h.above⟩

theorem from_three (hs : standard (limit P ++ [(3,0,0)])) : standard (put P) := by
  let N := limit P ++ [(3,0,0)]
  obtain ⟨_,ha,hb,hc⟩ := cols P
  have h0 (i : Nat) (hi : i < (limit P).length) : col N i = col (limit P) i := by
    rw [← col_take _ hi];unfold N;rw [List.take_left]
  have he := Quad.len P
  have ht : col N (limit P).length = (3,0,0) := Blocks.col_right _ [(3,0,0)] 0
  have h1 := (h0 _ (by omega : P.length+1 < (limit P).length)).trans ha
  have h2 := (h0 _ (by omega : P.length+2 < (limit P).length)).trans hb
  have h3 := (h0 _ (by omega : P.length+3 < (limit P).length)).trans hc
  have hp : par N 0 (limit P).length = some (P.length+1) := by
    rw [par0_spec,e0_of_col ht,e0_of_col h1]
    refine ⟨by omega,by decide,?_⟩
    intro i hi hl
    rcases show i = P.length+2 ∨ i = P.length+3 by omega with rfl|rfl
    · rw [e0_of_col h2]
    rw [e0_of_col h3]
  have hh : Copy N (limit P) (P.length+1) 0 0 :=
    copy (row _ _) hp (by decide) rfl rfl
  exact Levels.lower_index_all (by decide) (Index.LinkFirst.erase_mark (by decide)
    (hh.first hs h1).2) (by decide)

theorem from_five (hs : standard (limit P ++ [c])) (h : 3 ≤ c.1 ∨ c.1 = 2 ∧ 1 ≤ c.2.1) :
    standard (put P) := by
  obtain ⟨d,r,t⟩ := c
  rcases h with hd|⟨hd,hr⟩
  · exact from_three (Index.LinkFirst.down (by decide) hd hs)
  change d = 2 at hd
  subst d
  exact Levels.lower_index_all (by decide) (Index.LinkFirst.erase_mark (by decide) hs) hr

theorem from_four (hs : standard (Alternating.limit P ++ [(4,0,0)])) :
    standard (Alternating.limit P ++ [(3,2,0)]) := by
  let N := Alternating.limit P ++ [(4,0,0)]
  have he := Alternating.len P
  have ht : col N (Alternating.limit P).length = (4,0,0) := Blocks.col_right _ [(4,0,0)] 0
  have h1 : col N (P.length+2) = (3,2,0) := by
    rw [← col_take _ (by omega : P.length+2 < (Alternating.limit P).length)]
    unfold N;rw [List.take_left,Alternating.form];exact Blocks.col_right _ _ 2
  have hp : par N 0 (Alternating.limit P).length = some (P.length+2) := by
    rw [par0_spec,e0_of_col ht,e0_of_col h1];exact ⟨by omega,by decide,by intros;omega⟩
  have hh : Copy N (Alternating.limit P) (P.length+2) 0 0 :=
    copy (row _ _) hp (by decide) rfl rfl
  exact (hh.first hs h1).2

theorem from_middle (ha : Atomic P) (hf : col P 1 = (1,1,1)) (hl : 1 < P.length)
    (hs : standard (Alternating.limit P ++ [(3,1,0)])) : standard (put P) := by
  let N := Alternating.limit P ++ [(3,1,0)]
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have he := Alternating.len P
  have ht : col N (Alternating.limit P).length = (3,1,0) := Blocks.col_right _ [(3,1,0)] 0
  have hp : N.take P.length = P := by simp [N,Alternating.form,List.append_assoc]
  have hz : col N 0 = (0,0,0) := Principal.head (⟨_,hs⟩ : trio.State)
  have hf' : col N 1 = (1,1,1) := by rw [← col_take _ hl,hp,hf]
  have hc (j : Nat) (hj : j < 3) : col N (P.length+j) = col Alternating.tailM j := by
    rw [← col_take _ (by omega : P.length+j < (Alternating.limit P).length)]
    unfold N;rw [List.take_left,Alternating.form,Blocks.col_right]
  have h1 : col N P.length = (1,1,0) := hc 0 (by decide)
  have h2 : col N (P.length+1) = (2,2,1) := hc 1 (by decide)
  have h3 : col N (P.length+2) = (3,2,0) := hc 2 (by decide)
  have h0 := (Woods.Seat.start hi ha hp).parent (e0_of_col h1)
  have hp' : par N 0 (P.length+1) = some P.length := by
    rw [par0_spec,e0_of_col h2,e0_of_col h1];exact ⟨by omega,by decide,by intros;omega⟩
  have hq : par N 0 (Alternating.limit P).length = some (P.length+1) := by
    rw [par0_spec,e0_of_col ht,e0_of_col h2]
    exact ⟨by omega,by decide,fun i h h' => by rw [show i = P.length+2 by omega,e0_of_col h3]⟩
  have hu : par N 1 (Alternating.limit P).length = some 0 := by
    rw [par,hq,he,climb,if_neg (by rw [← he,e1_of_col h2,e1_of_col ht];decide),
      hp',climb,if_neg (by rw [← he,e1_of_col h1,e1_of_col ht];decide),h0,climb,
      if_pos (by rw [← he,e1_of_col hz,e1_of_col ht];decide)]
  have hh : Copy N (Alternating.limit P) 0 3 0 :=
    copy (row _ _) hu (by decide) (by rw [e0_of_col hz];rfl) rfl
  obtain ⟨hj,hj'⟩ := hh.after (i:=1) (by omega)
  rw [Nat.zero_add,e0_of_col hf'] at hj'
  have hs' := (Sibling.extend ⟨.exp 2 hs.1,expand_ne_SRO hs.1 _⟩ (hh.first hs hz).1 hj hj').2
  apply from_three
  rw [Quad.form]
  exact Index.LinkFirst.down (by decide) (by decide) hs'


theorem higher (h : Edge band A) (hs : standard (Alternating.limit A.1 ++ [c]))
    (hc : TRIO.collt (3,0,0) c) : standard (put A.1) := by
  have hh := h.large.length
  apply from_middle h.large.atomic (Upper.front h.above) (by omega)
  obtain ⟨d,r,t⟩ := c
  simp only [TRIO.collt] at hc
  by_cases hd : 4 ≤ d
  · exact Levels.lower_index_all (by decide) (from_four (Index.LinkFirst.down (by decide) hd hs))
      (by decide)
  have he : d = 3 := by omega
  subst d
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hr : 1 ≤ r := by
    by_contra! hl
    have hh : col (Alternating.limit A.1 ++ [(3,r,t)]) (Alternating.limit A.1).length = (3,r,t) :=
      Blocks.col_right _ [(3,r,t)] 0
    have he := hi.r12 _ ((e1_of_col hh).trans (show r = 0 by omega))
    rw [e2_of_col hh] at he;omega
  exact Levels.lower_index_all (by decide) (Index.LinkFirst.erase_mark (by decide) hs) hr

theorem upgrade (h : Edge band A) (hs : standard (Badge.ext A.1 (3,2,1))) : standard (put A.1) := by
  obtain ⟨ha,hb,he⟩ := Badge.pair_cols A.1 (3,2,1)
  have hp : par (Badge.ext A.1 (3,2,1)) 2 (Badge.base A.1).length = some A.1.length := by
    rw [Badge.len] at he
    rw [par,Badge.high_parent rfl rfl,Badge.len,climb,if_pos (by rw [e2_of_col ha,e2_of_col he];decide)]
  unfold Badge.ext at ha
  have hh : Copy (Badge.ext A.1 (3,2,1)) (Badge.base A.1) A.1.length 2 1 :=
    copy (row _ _) hp (by decide) (by rw [e0_of_col ha];rfl) (by rw [e1_of_col ha];rfl)
  obtain ⟨hi,hc⟩ := hh.after (i:=1) (by rw [Badge.len];omega)
  rw [e0_of_col hb] at hc
  have ht := (Sibling.extend ⟨.exp 2 hs.1,expand_ne_SRO hs.1 _⟩ (hh.first hs ha).1 hi hc).2
  exact higher h ht (.inl (show 3 < 2+2 by decide))

def Next (c : Nat × Nat × Nat) := 3 ≤ c.1 ∨ c.1 = 2 ∧ 1 ≤ c.2.1

theorem fifth (h : Edge band A) (hi : i < A.1.length) (hc : col A.1 i = (1,1,0))
    (hz : col A.1 (i+2) = (3,2,0)) (hy : col A.1 (i+3) = (3,0,0)) :
    i+4 < A.1.length ∧ Next (col A.1 (i+4)) := by
  obtain ⟨he,hu,_⟩ := Stripe.third (Quad.prev (before_five h)) hi hc
  have hk := (fourth (before_five h) hi hc hz).1
  have hp : 0 < i := by
    by_contra! hn
    rw [show i = 0 by omega,Principal.head A] at hc; contradiction
  have hn := Blocks.drop h.clean hi hp
  have hd (j : Nat) (hj : j < A.1.length) :
      A.1.drop j = col A.1 j :: A.1.drop (j+1) := by
    rw [List.drop_eq_getElem_cons hj]
    simp [col,List.getD_eq_getElem?_getD,hj]
  rw [hd i hi,hc,hd (i+1) (by omega),he,hd (i+2) hu,hz,hd (i+3) hk,hy] at hn
  have hx : ¬ TRIO.seqlex (A.1.drop (i+4)) [(2,1,0)] :=
    fun e => hn (.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,e⟩⟩⟩⟩)
  have hl : i+4 < A.1.length := by
    by_contra! hl
    rw [List.drop_eq_nil_of_le hl] at hx
    exact hx (by simp [TRIO.seqlex])
  rw [hd _ hl] at hx
  have hh : ¬ TRIO.collt (col A.1 (i+4)) (2,1,0) := fun e => hx (.inl e)
  simp only [TRIO.collt] at hh
  exact ⟨hl,by unfold Next;omega⟩

theorem fan_eq (hh : rank Fan.summit ≤ rank A) (hl : A.1.length = 4)
    (hz : entry A.1 2 2 = 0) (h0 : entry A.1 0 3 = 2) (h1 : entry A.1 1 3 = 0) :
    A = Fan.summit := by
  have hi := (sInvX_std' A.2.1).resolve_left A.2.2
  have hf := Upper.front hh
  have hb := (Triple.first_three hh).2
  have hp : par A.1 0 2 = some 1 := by
    rw [par0_spec,e0_of_col hf]
    exact ⟨by decide,by omega,by intros;omega⟩
  have he := hi.r0p _ _ hp
  have hr := hi.loc.2.1 _ _ (e2_of_col hf) (mem_children_iff.mpr ⟨by omega,hp⟩)
  rw [e0_of_col hf] at he
  rw [e1_of_col hf] at hr
  have ha := Stripe.first hh
  have hc : col A.1 2 = (2,1,0) := by rw [col_eq_entries,he,show entry A.1 1 2 = 1 by omega,hz]
  have hd : col A.1 3 = (2,0,0) := by rw [col_eq_entries,h0,h1,hi.r12 _ h1]
  apply Subtype.ext
  have h := (Sibling.extend A.2 (i:=0) rfl (by omega) (Principal.head A)).1
  have h' := (Sibling.extend A.2 h (by omega) hf).1
  have h'' := (Sibling.extend A.2 h' (by omega) hc).1
  have ht := (Sibling.extend A.2 h'' (by omega) hd).1
  rw [List.take_of_length_le (by omega)] at ht; exact ht


theorem standard_band (h : Edge band A) : standard (put A.1) := by
  by_cases hf : A = Fan.summit
  · subst A;exact roof.2
  obtain ⟨N,hs,he,hr⟩ := Replay.witness A.2 h.large (Upper.front h.above)
  have hh : col N (A.1.length+1) = (2,2,1) ∧ A.1.length+2 < N.length ∧
      Stripe.Good (col N (A.1.length+2)) ∧
      (col N (A.1.length+2) = (3,2,0) →
       A.1.length+3 < N.length ∧ 3 ≤ entry N 0 (A.1.length+3) ∧
       (col N (A.1.length+3) = (3,0,0) →
        A.1.length+4 < N.length ∧ Next (col N (A.1.length+4)))) := by
    rcases hr with ⟨hl,hv,hh,hr,hz,hm⟩|⟨j,_,hj,hl,hv⟩
    · obtain ⟨ha,hb⟩ := Triple.first_three h.above
      refine ⟨hv,by omega,⟨?_,hr ha hb (Stripe.first h.above)⟩,?_⟩
      · change 3 ≤ entry N 0 _
        rw [hh 2 ha];omega
      intro hc
      have ht := (hz 2 ha).symm.trans (e2_of_col hc)
      obtain ⟨hi,hd⟩ := next_col h.above ht
      refine ⟨by omega,by rw [hh 3 hi];omega,?_⟩
      intro hd'
      have hp : 4 < A.1.length := by
        by_contra! he'
        have h0 := hh 3 hi
        have h1 := hm 3 hi
        rw [e0_of_col hd'] at h0
        rw [e1_of_col hd'] at h1
        exact hf (fan_eq h.above (by omega) ht (by omega) (by omega))
      have h4 := h.large.atomic.2 4 (by decide) hp
      have hv := hh 4 hp
      have hu := hm 4 hp
      refine ⟨by omega,?_⟩
      change 3 ≤ entry N 0 _ ∨ entry N 0 _ = 2 ∧ 1 ≤ entry N 1 _
      by_contra! hn
      have h1 : entry A.1 1 4 = 0 := by omega
      apply h.large.free 4 hp
      rw [col_eq_entries,show entry A.1 0 4 = 1 by omega,h1,
        ((sInvX_std' A.2.1).resolve_left A.2.2).r12 _ h1]
    have h0 := hv 0 (by omega)
    rw [Nat.add_zero,Nat.add_zero,← col_take _ (by omega : A.1.length < A.1.length+1),
      he,lastcol] at h0
    obtain ⟨hu,hk,hg⟩ := Stripe.third (Quad.prev (before_five h)) hj h0.symm
    refine ⟨(hv 1 (by omega)).trans hu,by omega,by rw [hv 2 (by omega)];exact hg,?_⟩
    intro hc
    rw [hv 2 (by omega)] at hc
    obtain ⟨hi,hd⟩ := fourth (before_five h) hj h0.symm hc
    refine ⟨by omega,by rw [e0_of_col (hv 3 (by omega))];exact hd,?_⟩
    intro h3
    rw [hv 3 (by omega)] at h3
    obtain ⟨hl',hf'⟩ := fifth h hj h0.symm hc h3
    exact ⟨by omega,by rw [hv 4 (by omega)];exact hf'⟩
  obtain ⟨hc,hi,hg,h4⟩ := hh
  have ht : N.take (A.1.length+2) = Badge.base A.1 := by
    rw [(Sibling.extend hs he (by omega) hc).1]
    simp [diag,Badge.base,Badge.pair,Badge.marked]
  rcases cases_three hg (P := A.1) (Sibling.extend hs ht hi rfl).2 with hz|hz
  · obtain ⟨hl,hd,h5⟩ := h4 hz
    have hv := (Sibling.extend hs ht hi hz).1
    by_cases hy : col N (A.1.length+3) = (3,0,0)
    · obtain ⟨hl',hh'⟩ := h5 hy
      have hv' : N.take (A.1.length+4) = limit A.1 := by
        rw [Quad.form];exact (Sibling.extend hs hv hl hy).1
      exact from_five (Sibling.extend hs hv' hl' rfl).2 hh'
    apply higher h (Sibling.extend hs hv hl rfl).2
    change TRIO.collt (3,0,0) (col N (A.1.length+3))
    rw [col_eq_entries] at hy ⊢
    simp only [TRIO.collt,Prod.mk.injEq] at hy ⊢
    omega
  exact upgrade h (Sibling.extend hs ht hi hz).2

#print axioms standard_band
end End
end Quad
end Ytosk.Inverse.Weak
