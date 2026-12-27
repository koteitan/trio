import Inverse.GroveRead

/-! # Standardness of the five columns at an admissible prefix -/
namespace Ytosk.Inverse.Grove.Peak
open T Forest Levels
open Normal (feed omega_psi omega_ot)
open Stack (Tree Roots)
open Principal (standard)
open Weak (Base)
open Weak.Upper (threshold)
open Low (part Large)
variable {P M N R : Mat} {b x t : T} {i j n : Nat} {A B : trio.State}

open Graft
open Weak.Quad (block next_col fourth cases_three)
open Weak.Quad.End (before_five fan_eq)
open Weak.Blocks (Edge)
variable {c : Nat × Nat × Nat}

theorem prior_edge (g : Edge band A) : Edge Weak.Quad.End.band A :=
  ⟨g.large,fun Q hn hl hu => g.clean Q hn hl (TRIO.seqlex_trans hu
    ((TRIO.seqlex_append_cancel _).mpr (Search.lex_iff.mp (by decide)))),g.above⟩

theorem fifth (hs : standard (Weak.Quad.limit P ++ [c])) (h : 3 ≤ c.1 ∨ c.1 = 2 ∧ 2 ≤ c.2.1) :
    standard (put P) := by
  rw [put,band,← List.append_assoc]
  obtain ⟨d,r,t⟩ := c
  rcases h with hd|⟨hd,hr⟩
  · exact Weak.Stairs.from_three (Index.LinkFirst.down (by decide) hd hs)
  change d = 2 at hd
  subst d
  exact Levels.lower_index_all (by decide) (Index.LinkFirst.erase_mark (by decide) hs) hr


theorem replay (h : Edge band A) (hs : standard N)
    (he : N.take (A.1.length+4) = Weak.Quad.limit A.1)
    (hp : 0 < j) (hj : j+4 ≤ A.1.length)
    (hl : A.1.length+(A.1.length-j) ≤ N.length)
    (hv : ∀ i < A.1.length-j, col N (A.1.length+i) = col A.1 (j+i)) :
    standard (put A.1) := by
  have hi := Weak.Blocks.drop h.clean (by omega : j < A.1.length) hp
  have hd : A.1.drop j = block ++ A.1.drop (j+4) := by
    have hh : (A.1.drop j).take 4 = block := by
      apply List.ext_getElem
      · simp [block];omega
      intro i hi hi'
      have hi4 : i < 4 := hi'
      have hh := hv i (by omega)
      rw [← col_take _ (by omega : A.1.length+i < A.1.length+4),he,Weak.Quad.limit,Blocks.col_right] at hh
      rw [List.getElem_take,List.getElem_drop]
      simpa [col,List.getD_eq_getElem?_getD,hi',show j+i < A.1.length by omega] using hh.symm
    rw [← hh,← List.drop_drop,List.take_append_drop]
  rw [hd,band,TRIO.seqlex_append_cancel] at hi

  have hx : j+4 < A.1.length := by
    by_contra! hh
    rw [List.drop_eq_nil_of_le hh] at hi
    exact hi (by simp [TRIO.seqlex])
  have hn : ¬ TRIO.collt (col N (A.1.length+4)) (2,2,0) := by
    rw [hv 4 (by omega)]
    rw [List.drop_eq_getElem_cons hx] at hi
    simpa [col,List.getD_eq_getElem?_getD,hx] using
      (show ¬ TRIO.collt (A.1[j+4]) (2,2,0) from fun e => hi (.inl e))
  apply fifth (Sibling.extend hs he (by omega) rfl).2
  simp only [TRIO.collt] at hn
  omega

theorem standard_put (g : Edge band A) : standard (put A.1) := by
  by_cases hf : A = Fan.summit
  · subst A;rw [put,band,← List.append_assoc];exact Weak.Stairs.fan_higher
  have h := prior_edge g
  obtain ⟨N,hs,he,hr⟩ := Weak.Replay.fresh A.2 h.large (Weak.Upper.front h.above)
  have hh : col N (A.1.length+1) = (2,2,1) ∧ A.1.length+2 < N.length ∧
      Weak.Stripe.Good (col N (A.1.length+2)) ∧
      (col N (A.1.length+2) = (3,2,0) →
       A.1.length+3 < N.length ∧ 3 ≤ entry N 0 (A.1.length+3) ∧
       (col N (A.1.length+3) = (3,0,0) →
        N.take (A.1.length+4) = Weak.Quad.limit A.1 → standard (put A.1))) := by
    rcases hr with ⟨⟨hl,hv,hh,hr,hz,hm⟩,hh1⟩|⟨j,hj0,hj,hl,hv⟩
    · obtain ⟨ha,hb⟩ := Weak.Triple.first_three h.above
      refine ⟨hv,by omega,⟨?_,hr ha hb (Weak.Stripe.first h.above)⟩,?_⟩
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
      intro hv'
      apply fifth (Sibling.extend hs hv' (by omega) rfl).2
      rw [col_eq_entries]
      dsimp only
      by_cases he : entry A.1 0 4 = 1
      · have := hh1 _ hp (by decide) he;omega
      omega
    have h0 := hv 0 (by omega)
    rw [Nat.add_zero,Nat.add_zero,← col_take _ (by omega : A.1.length < A.1.length+1),
      he,lastcol] at h0
    obtain ⟨hu,hk,hg⟩ := Weak.Stripe.third (Weak.Quad.prev (before_five h)) hj h0.symm
    refine ⟨(hv 1 (by omega)).trans hu,by omega,by rw [hv 2 (by omega)];exact hg,?_⟩
    intro hc
    rw [hv 2 (by omega)] at hc
    obtain ⟨hi,hd⟩ := fourth (before_five h) hj h0.symm hc
    refine ⟨by omega,by rw [e0_of_col (hv 3 (by omega))];exact hd,?_⟩
    intro _ hv'
    exact replay g hs hv' hj0 (by omega) hl hv
  obtain ⟨hc,hi,hg,h4⟩ := hh
  have ht : N.take (A.1.length+2) = Badge.base A.1 := by
    rw [(Sibling.extend hs he (by omega) hc).1]
    simp [diag,Badge.base,Badge.pair,Badge.marked]
  rcases cases_three hg (P := A.1) (Sibling.extend hs ht hi rfl).2 with hz|hz
  · obtain ⟨hl,hd,h5⟩ := h4 hz
    have hv := (Sibling.extend hs ht hi hz).1
    by_cases hy : col N (A.1.length+3) = (3,0,0)
    · have hv' : N.take (A.1.length+4) = Weak.Quad.limit A.1 := by
        rw [Weak.Quad.form];exact (Sibling.extend hs hv hl hy).1
      exact h5 hy hv'
    rw [put,band,← List.append_assoc]
    apply Weak.Stairs.higher h (Sibling.extend hs hv hl rfl).2
    change TRIO.collt (3,0,0) (col N (A.1.length+3))
    rw [col_eq_entries] at hy ⊢
    simp only [TRIO.collt,Prod.mk.injEq] at hy ⊢
    omega
  rw [put,band,← List.append_assoc]
  exact Weak.Stairs.upgrade h (Sibling.extend hs ht hi hz).2


open BMRank (rank Correct)
open Weak.Blocks (Rule Pending)

theorem lower_arg (h : Edge band A) (s : Base A.1 b) (ha : A ≠ Fan.summit) : bound ≤ b := by
  have hl := h.above.lt_of_ne (fun e => ha (Common.injective e.symm))
  have hh : rank roof ≤ rank A :=
    Criterion.lex_le (h.clean Fan.summit.1 Weak.fan_base.atomic.1 (Peel.lex.mp hl))
  rcases hh.eq_or_lt with he|he
  · rw [← Common.injective he] at s
    exact (psi.inj (roof_tree.eval.symm.trans s.tree.eval)).2.1.le
  have hv := s.tree.cut.smaller (A:=A) .refl (BMRank.rank_lt_iff.mp he)
    (Tower.val s.tree) (Tower.val roof_tree)
  exact ((psi_lt_psi_z_iff.mp hv).resolve_left (lt_irrefl _)).2.le

theorem step : Weak.Higher.Step band bound := by
  have hb : Weak.Copies.Block band := Weak.Blocks.more Weak.Quad.block_ok 2
  refine ⟨hb,le_rfl,by decide,Search.lex_iff.mp (by decide),standard_put,?_⟩
  intro A b h s hl
  have hs := standard_put h
  have ht : Large (put A.1) bound := by
    unfold Large
    rw [raw s hl hs,summands_app]
    intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact hl q hq
    rw [show q = part bound from List.mem_singleton.mp hq]
  have hh : Limit.High (Snoc.arg (put A.1)) := fun q hq => (Low.part_le _).trans (ht q hq)
  have ha := (Weak.Blocks.large h.large hb).atomic
  by_cases he : A = Fan.summit
  · subst A;exact ⟨bound,⟨ha,roof_tree,hh⟩,ht⟩
  exact ⟨_,⟨ha,tree h.large s hl (lower_arg h s he) hs,hh⟩,ht⟩

theorem rule : Rule band threshold := Weak.Higher.rule step

theorem rank_iff : Complete ↔ ∀ A, Earlier A → Pending rule A → Correct A :=
  Weak.Blocks.rank_iff rule

theorem bounds_iff : Complete ↔ ∀ A, Earlier A → Pending rule A → Remaining.At A.1 :=
  Weak.Blocks.bounds_iff rule

theorem above_roof (h : Pending rule A) : rank roof < rank A := by
  have hf : Edge band Fan.summit :=
    ⟨Weak.fan_regular.toLarge,Weak.Blocks.clean_fan rule.block,le_rfl⟩
  exact h.2.2 _ hf h.2.1

#print axioms standard_put
#print axioms step
#print axioms rank_iff
#print axioms bounds_iff
#print axioms above_roof
end Ytosk.Inverse.Grove.Peak

