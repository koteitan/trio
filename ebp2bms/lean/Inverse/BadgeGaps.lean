import Inverse.BadgeStandard
/-! # What can immediately follow (110)(221) in a remaining gap -/
namespace Ytosk.Inverse.Gaps
open T Forest Groups Markers Badge
open BMRank (rank)
open Principal (standard)
open Witness (highM)
variable {P M N Q : Mat} {k : Nat} {W : List Mat} {D : trio.State} {a c : Nat × Nat × Nat}

theorem before_copy (hs : standard N) (hn : N ≠ []) (hh : TRIO.seqlex D.1 N)
    (hd : D.1 = M ++ c::Q) (he : (expand N k).take (M.length+1) = M ++ [a]) :
    ¬ TRIO.collt a c := by
  let B : trio.State := ⟨_,hs⟩
  have hl : rank D < rank B := Peel.lex.mpr hh
  rw [BMRank.eqn B hn,Ordinal.lt_iSup_iff] at hl
  obtain ⟨n,hg⟩ := hl
  have hu := Criterion.not_lex ((Order.lt_succ_iff.mp hg).trans
    (BMRank.le (expansion_reach B (Nat.le_add_right n k))))
  obtain ⟨L,hh'⟩ := expansion_prefix N (Nat.le_add_left k n)
  have hm := List.take_append_drop (M.length+1) (expand N k)
  rw [he] at hm
  intro hc
  apply hu
  change TRIO.seqlex (expand N (n+k)) D.1
  rw [hd,hh',← hm,List.append_assoc,List.append_assoc,TRIO.seqlex_append_cancel,List.singleton_append]
  exact .inl hc

theorem first_prefix (h : High (Snoc.first k).1) : Badge.Prefix (Snoc.first k).1 := by
  have ht := h.size
  change 1 < (expand SRO k).length at ht
  change Badge.Prefix (expand SRO k)
  rw [expand_SRO_eq] at ht ⊢
  rw [Mlen_length] at ht
  exact .inr ⟨by rw [Mlen_length];omega,by rw [Mlen_col (by omega)];rfl⟩

theorem pack_prefix (k : Nat) (W : List Mat) : Badge.Prefix (pack k W) := by
  cases k with
  | zero =>
    cases W with
    | nil => exact .inl rfl
    | cons M W =>
      right
      exact ⟨by simp [pack,Groups.chain,stem_length,pieces,piece,width],
        Groups.first (L := (M::W).map label) (by simp) (stem 0)⟩
  | succ k =>
    have hl : 2 < (stem (k+1)).length := by rw [stem_length];unfold width;omega
    right
    rw [pack,Groups.chain]
    refine ⟨by rw [List.length_append];omega,?_⟩
    rw [← col_take _ hl,List.take_left,stem,Mlen_col (by unfold width;omega)];rfl

def Unresolved (P : Mat) (c : Nat × Nat × Nat) (Q : Mat) : Prop :=
  (c = (2,2,0) ∧ Q ≠ []) ∨ (P ≠ highM.1 ∧
    (c = (2,2,1) ∨ c = (3,0,0) ∨ c = (3,1,0) ∨ c = (3,2,0) ∨ c = (3,2,1)))

theorem beyond (h : High P) (hp : Badge.Prefix P) (hd : D.1 = base P ++ c::Q)
    (hu : TRIO.collt (2,2,0) c) : Unresolved P c Q := by
  right
  have hn : P ≠ highM.1 := by
    intro he
    subst P
    have hh : TRIO.seqlex D.1 (highM.1 ++ [(1,1,1)]) := by
      rw [hd,Badge.base,List.append_assoc,TRIO.seqlex_append_cancel]
      exact .inl (by simp [TRIO.collt])
    exact before_copy h.ext (by simp) hh hd (k := 3) (by decide) hu
  refine ⟨hn,?_⟩
  obtain ⟨hl,hf⟩ := hp.resolve_left hn
  have hs : standard (ext P (3,2,0)) :=
    upper (lift_three h.base.seed.atomic h.size h.front h.ext hl hf)
  have hne : c ≠ (3,1,1) := by
    intro he;subst c
    have hh : TRIO.seqlex D.1 (ext P (3,2,0)) := by
      rw [hd,ext,TRIO.seqlex_append_cancel];exact .inl (by simp [TRIO.collt])
    have hg : (expand (ext P (3,2,0)) 2).take ((base P).length+1) = base P ++ [(3,1,0)] := by
      have ha := (pair_cols P (3,2,0)).1
      unfold ext at ha
      have hx : Sibling.Copy (ext P (3,2,0)) (base P) P.length 2 0 :=
        Sibling.copy (Sibling.row _ _) (high_parent rfl rfl) (by decide) (by rw [e0_of_col ha];rfl) rfl
      exact (hx.first hs ha).1
    exact before_copy hs (by simp [ext]) hh hd hg (by simp [TRIO.collt])
  have hs' : standard (ext P c) := by
    have hx : D.1 = ext P c ++ Q := by simp [hd,ext]
    obtain ⟨E,he⟩ := prefix_state hx
    rw [← he];exact E.2
  have hi := (sInvX_std' hs'.1).resolve_left hs'.2
  obtain ⟨ha,hb,he⟩ := pair_cols P c
  have hz := hi.z2 (base P).length
  have h0 := hi.r12 (base P).length
  rw [e2_of_col he] at hz
  rw [e1_of_col he,e2_of_col he] at h0
  have hm : c.1 = 2 → c.2.1 ≤ 2 := by
    intro hv
    have := hi.r1s _ _ (after_two hv)
    rw [e1_of_col he,e1_of_col ha] at this; exact this
  have hh : 2 < c.1 → c.1 = 3 ∧ c.2.1 ≤ 2 := by
    intro hv
    have hx : par (ext P c) 0 (base P).length = some (P.length+1) := by
      rw [par0_spec,e0_of_col hb,e0_of_col he,len]
      exact ⟨by omega,hv,by intro i hi hi';omega⟩
    have hv' := hi.r0p _ _ hx
    have hx' := hi.loc.2.1 _ _ (e2_of_col hb) (mem_children_iff.mpr ⟨by simp [ext],hx⟩)
    rw [e0_of_col he,e0_of_col hb] at hv'
    rw [e1_of_col he,e1_of_col hb] at hx'
    exact ⟨hv',hx'⟩
  obtain ⟨i,j,l⟩ := c
  dsimp only at hz h0 hm hh
  simp only [Prod.mk.injEq,ne_eq,TRIO.collt] at hu hne ⊢
  omega

theorem classify (hc : Limit.Core D) (h : High P) (hp : Badge.Prefix P)
    (hd : D.1 = base P ++ c::Q) : Snoc.Ready D.1 ∨ Unresolved P c Q := by
  by_cases hu : TRIO.seqlex (Badge.limit P) D.1
  · rw [hd,Badge.limit,TRIO.seqlex_append_cancel] at hu
    rcases hu with he|⟨he,hh⟩
    · exact .inr (beyond h hp hd he)
    exact .inr (.inl ⟨he.symm,by intro h;rw [h] at hh;exact seqlex_irrefl _ hh⟩)
  exact .inl (full_range h (limit_std h hp) D hc
    (by rw [hd,Badge.base,List.append_assoc];exact TRIO.seqlex_prefix (by simp) _) hu)

theorem complete_above_badge
    (low : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ P, High P → Badge.Prefix P →
      ∀ c Q, D.1 = base P ++ c::Q → Unresolved P c Q → Snoc.Ready D.1)
    (high : ∀ D : trio.State, Earlier D → Limit.Core D → ∀ k W, High (pack k W) →
      Gap D k W → Side D (pack k W) → Snoc.Ready D.1) : Complete := by
  apply complete_of_outside
  intro D ih hc ha hb
  have go (P : Mat) (h : High P) (hp : Badge.Prefix P) (hl : TRIO.seqlex P D.1)
      (Q : Mat) (hd : D.1 = P ++ (1,1,0)::Q) : Snoc.Ready D.1 := by
    rcases later hc h hl hd with hr|hr
    · exact hr
    rcases h.above hc hr with hr|⟨c,R,he⟩
    · exact hr
    have he' : D.1 = base P ++ c::R := by simpa [Ridge.limit,Graft.diag,Badge.base,pair,marked] using he
    exact (classify hc h hp he').elim id (low D ih hc P h hp c R he')
  rcases split hc ha hb with ⟨k,he⟩|⟨k,he⟩|⟨k,W,he⟩
  · apply Strip.ready he _ ih
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz] at he
    have hh := above_zero hc
    rw [he] at hh; exact seqlex_irrefl _ hh
  · obtain ⟨Q,hd,_⟩ := only_low hc he
    exact go _ (start_high hc ih he) (first_prefix (start_high hc ih he)) he.lower Q hd
  obtain ⟨a,Q,hd,hq⟩ := four hc he
  have ht := pack_high hc ih he
  rcases hq with rfl|hq
  · exact go _ ht (pack_prefix k W) he.1.lower Q hd
  exact high D ih hc k W ht he ⟨a,Q,hd,hq⟩

#print axioms complete_above_badge
end Ytosk.Inverse.Gaps
