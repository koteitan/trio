import Inverse.LowSearch

/-! # Recovering a well-formed root argument throughout a (110) interval -/
namespace Ytosk.Inverse.Low
open T Relation Forest Graft
open Stack (Tree)
open Principal (standard)
variable {P Q M : Mat} {x y b : T} {D A : trio.State}

def Range (P M : Mat) : Prop :=
  ∀ D : trio.State, Limit.Core D → TRIO.seqlex P D.1 → ¬ TRIO.seqlex M D.1 → Snoc.Ready D.1

theorem Range.refl (P : Mat) : Range P P := fun _ _ hl hh => (hh hl).elim

theorem Range.trans (hl : Range P Q) (hr : Range Q M) : Range P M := by
  intro D hc hp hd
  by_cases h : TRIO.seqlex Q D.1
  · exact hr D hc h hd
  exact hl D hc hp h

theorem Range.step (hs : standard M) (hn : M ≠ []) (hr : Snoc.Ready M)
    (h : ∀ n, Range P (expand M n)) : Range P M := by
  intro D hc hp hd
  rcases TRIO.seqlex_total D.1 M with he|he|he
  · rwa [he]
  · let A : trio.State := ⟨_,hs⟩
    have hh : BMRank.rank D < BMRank.rank A := Peel.lex.mpr he
    rw [BMRank.eqn A hn,Ordinal.lt_iSup_iff] at hh
    obtain ⟨n,hl⟩ := hh
    exact h n D hc hp (Criterion.not_lex (Order.lt_succ_iff.mp hl))
  contradiction

theorem Range.seed (s : Graft.Seed P b) : Snoc.Ready P := by
  refine ⟨?_,s.argOT⟩
  unfold Certified; rw [s.tree.eval]; exact s.tree

theorem Range.to_diag (ha : Atomic P) (hs : standard (diag P)) : Range P (diag P) := by
  intro D hc hp hd
  exfalso
  rcases TRIO.seqlex_total D.1 (diag P) with he|he|he
  · apply hc.2.2.2
    rw [he,diag_len,Nat.add_sub_cancel,lastcol]
  · have hb : Gaps.Between D P (1,1,0) := ⟨hp,he,hs⟩
    obtain ⟨a,Q,hq,hu⟩ := hb.start
    have hh : col D.1 P.length = a := by rw [hq]; exact Blocks.col_right P (a::Q) 0
    have hl : P.length < D.1.length := by rw [hq]; simp
    have hx := hc.1.2 _ (List.length_pos_iff.mpr ha.1) hl
    have ht := hc.2.2.1 _ hl
    have hz := ((sInvX_std' D.2.1).resolve_left D.2.2).r12 P.length
    rw [← hh] at hu
    simp only [col_eq_entries,TRIO.collt,ne_eq,Prod.mk.injEq] at hu ht
    omega
  contradiction

theorem range_put (ht : Tree M x)
    (s : Graft.Seed P b) (h : Large P x) (hb : Below b x)
    (hs : standard (put P M)) : Range P (put P M) := by
  induction ht generalizing P b with
  | @node M x f std ne hr kids lt co ih =>
    have ht : Tree M x := .node f std ne hr kids lt co
    by_cases hn : M = []
    · subst M
      rw [show put P [] = diag P by simp [form,block,diag,TRIO.shiftr01]] at hs ⊢
      exact Range.to_diag s.atomic hs
    have hv := (build_seed ht s h hb hs).1
    have he (n : Nat) : standard (expand (put P M) n) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    apply Range.step hs hv.atomic.1 (Range.seed hv)
    intro n
    by_cases hz : col M (M.length-1) = (0,0,0)
    · have hh (n : Nat) : standard (series P (expand M 1) n) := by
        rw [← duplicate _ hn hz]; exact he _
      have hi := iterate (kids 1 hn) (fun s' h' hb' hs' => build (kids 1 hn) s' h' hb' hs')
        s (h.mono (lt 1 hn).le) (hb.mono (lt 1 hn).le) hh
      rw [duplicate _ hn hz]
      induction n with
      | zero => simpa [series] using Range.refl P
      | succ n rec =>
        have hx := hh (n+1)
        rw [series_succ] at hx ⊢
        exact rec.trans (ih 1 hn (hi n).1 (hi n).2.1 (hi n).2.2 hx)
    have hm := Peel.move (⟨M,std,ne⟩ : trio.State) hn hz
    have hh := he n
    rw [move _ hm] at hh ⊢
    exact ih n hn s (h.mono (lt n hn).le) (hb.mono (lt n hn).le) hh

theorem range_limit (s : Graft.Seed P b) (h : Large P (Om one)) (hs : standard (limit P)) :
    Range P (limit P) := by
  have hi := (sInvX_std' hs.1).resolve_left hs.2
  have hv := (limit_seed s h hs).1
  apply Range.step hs hv.atomic.1 (Range.seed hv)
  intro n
  cases n with
  | zero =>
    rw [limit_expand s.atomic hi]
    intro D hc _ hd
    exact (hd (TRIO.seqlex_nil_iff.mpr hc.1.1)).elim
  | succ n =>
    have hh : standard (expand (limit P) (n+1)) := ⟨.exp _ hs.1,expand_ne_SRO hs.1 _⟩
    rw [limit_step s.atomic hi] at hh ⊢
    have ht := limit_kid s h hs n
    exact range_put ht s (h.mono (val_lt_Om1 (Tower.val ht)).le) (tower_below _ _) hh

#print axioms range_limit
end Ytosk.Inverse.Low
