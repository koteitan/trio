import Inverse.VaultReturnSpanTrace

/-! # Allow the comparison induction to restart on a synchronized low branch -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace Broad

/-- A permitted extra starting point.  These data suffice even for comparisons
which leave the matched subtree via an upgrade to an earlier ancestor. -/
structure Start (M : Mat) (d j t : Nat) : Prop where
  gap : ReturnGap M d j t
  left : entry M 2 d = 0
  right : entry M 2 j = 0
  path : Anc0 M d (d+t)
  offset : entry M 0 d ≤ entry M 0 j
  sync : Synced M d j t
  transfer : StrictTransfer M d j t
  trace : Traceable M d j t

inductive Route (M : Mat) : Nat → Nat → Nat → Prop
  | base {d j t : Nat} (gap : Cut.Split M d j t) : Route M d j t
  | direct {d j t : Nat} (f : Immediate M d j) (gap : ReturnGap M d j t) : Route M d j t
  | restart {d j t : Nat} (start : Start M d j t) : Route M d j t
  | more {d j t s k u : Nat} (old : Route M d j t) (gap : ReturnGap M d j t)
      (next : Immediate M (j+s) k) (pos : 0 < u) (len : s+u ≤ t) (size : k+u ≤ M.length)
      (same : Aligned M (j+s) k u) : Route M (d+s) k u

structure Chain (M : Mat) (d j t : Nat) : Prop extends ReturnGap M d j t where
  std : standard M
  route : Route M d j t
  sync : Synced M d j t

theorem Chain.base (hs : standard M) (g : Cut.Split M d j t) : Chain M d j t :=
  ⟨⟨g.before,g.pos,g.size,g.same,g.drop⟩,hs,.base g,g.sync⟩

theorem Route.synced (hs : standard M) (hv : Prior M) (p : Route M d j t) :
    Synced M d j t := by
  induction p with
  | restart z => exact z.sync
  | base gap => exact gap.sync
  | direct f gap => exact f.synced hs hv gap.size.le gap.same
  | @more d j t s k u _ _ next _ len size same ih =>
    intro a ha b hb
    have old := ih (s+a) (by omega) (s+b) (by omega)
    simp only [← Nat.add_assoc] at old
    have tail := next.synced hs hv size same a ha b hb
    exact ⟨old.1.trans tail.1,old.2.trans tail.2⟩

theorem Route.before (p : Route M d j t) : d < j := by
  induction p with
  | restart z => exact z.gap.before
  | base gap => exact gap.before
  | direct _ gap => exact gap.before
  | more _ _ next _ _ _ _ ih => have := (mem_children next.child).1;omega

theorem Route.offset (hs : standard M) (p : Route M d j t) :
    entry M 0 d ≤ entry M 0 j ∧ Aligned M d j t := by
  induction p with
  | restart z => exact ⟨z.offset,z.gap.same⟩
  | base gap => exact ⟨gap.offset hs,gap.same⟩
  | direct f gap => exact ⟨(anc0_e0_lt f.path gap.before.ne).le,gap.same⟩
  | @more d j t s k u old _ next pos len size same ih =>
    have hd := anc0_e0_lt next.path (mem_children next.child).1.ne
    rcases ih with ⟨le,orig⟩
    have hl : s < t := by omega
    have := (orig s hl).1
    refine ⟨by omega,?_⟩
    intro a ha
    obtain ⟨h₀,h₁,h₂⟩ := orig (s+a) (by omega)
    simp only [← Nat.add_assoc] at h₀ h₁ h₂
    have he := same a ha
    exact ⟨by have := he.1;omega,h₁.trans he.2.1,h₂.trans he.2.2⟩


theorem Route.branch (hs : standard M) (p : Route M d j t) :
    Cut.Split M d j t ∨
    (entry M 2 d = 0 ∧ entry M 2 j = 0 ∧ Anc0 M d (d+t)) := by
  induction p with
  | restart z => exact .inr ⟨z.left,z.right,z.path⟩
  | base gap => exact .inl gap
  | direct f gap =>
    exact .inr ⟨f.zero,f.bottom,path_of_depth (by omega) (f.deep_left gap.before gap.same)⟩
  | @more d j t s k u old gap next pos len size same _ =>
    have hi := (mem_children next.child).1
    have deep := next.deep_left hi same
    refine .inr ⟨(gap.same s (by omega)).2.2.trans next.zero,next.bottom,?_⟩
    have path : Anc0 M (j+s) (j+s+u) := path_of_depth (by omega) deep
    rcases lt_or_eq_of_le len with h|h
    · apply path_of_depth (by omega)
      intro z hz hz'
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ z)
      have := (gap.same s (by omega)).1
      have := (gap.same a (by omega)).1
      have := deep (j+a) (by omega) (by omega)
      omega
    rw [Nat.add_assoc,h] at path ⊢
    exact gap.pull_path (old.offset hs).1 (by omega) path


theorem Route.guard (g : Route M d j t) (hs : standard M) (hv : Prior M)
    (ha : a < t) (hg : TRIO.le1 M m (d+a)) (hm : m < d+a) :
    ∃ b, TRIO.le1 M b (j+a) ∧ entry M 1 b = entry M 1 m ∧
      (valuation M).v b = (valuation M).v m := by
  induction g generalizing a with
  | restart z => exact z.transfer ha hg hm
  | base gap => exact ⟨_,gap.guard hs hv ha hg hm⟩
  | direct f gap => exact ⟨_,Hop.guard ⟨f,gap.pos,gap.size.le,gap.same⟩ hs hv ha hg hm⟩
  | @more d j t s k u old gap next pos len size same ih =>
    have h : Hop M (j+s) k u := ⟨next,pos,size,same⟩
    rw [Nat.add_assoc] at hg hm
    obtain ⟨b,hb,eb,vb⟩ := ih (a:=s+a) (by omega) hg hm
    have lt := (le1_window hg.2.1 (middle_ancestor hg)).mp hg _ (middle_ancestor hg)
      (.refl _) hm.ne'
    have he := (gap.same (s+a) (by omega)).2.1
    have hlt := (middle_ancestor hb).le.lt_of_ne (by intro eq;rw [eq] at eb;omega)
    rw [← Nat.add_assoc] at hlt hb
    obtain ⟨hc,ec,vc⟩ := h.guard hs hv ha hb hlt
    exact ⟨_,hc,ec.trans eb,vc.trans vb⟩


theorem Route.parents (hs : standard M) (hv : Prior M) (g : Route M d j t)
    (ha : a < t) : vOpt (valuation M) (par M 1 (j+a)) =
      vOpt (valuation M) (par M 1 (d+a)) := by
  have size : j+t ≤ M.length := by
    cases g with
    | base gap => exact gap.size.le
    | direct _ gap => exact gap.size.le
    | restart z => exact z.gap.size.le
    | more _ _ _ _ _ sz _ => exact sz
  have tr : StrictTransfer M d j t := fun h g' lt => g.guard hs hv h g' lt
  exact tr.parents hs (g.offset hs).2 g.before size ha

theorem Route.target (hs : standard M) (hv : Prior M) (g : Route M d j t)
    (hx : x+1 = d+t) (hy : y+1 = j+t)
    (hc : Candidate M y b (entry M 0 (x+1) + (entry M 0 j - entry M 0 d))) :
    (valuation (M.take (d+t+1))).v x = (valuation M).v b ∧
    topped (M.take (j+t)) b ≠ true := by
  induction g generalizing x y b with
  | restart z => exact z.trace hx hy hc
  | @base d j t gap =>
    obtain ⟨h₁,h₂,⟨m,hp,hq,he⟩,ha,hb,hn⟩ := hc
    obtain ⟨a,hab,hax,hua⟩ := Split.trace hs gap hx hy h₁ h₂ hp hq he ha hb hn
    refine ⟨Split.jump_value hs hv gap hx hab hax hua,?_⟩
    have ho := target_open hs hax hua
    rw [hx] at ho
    by_cases hda : d ≤ a
    · have ht := gap.top hda (by omega)
      rw [hab] at ht
      rwa [ht]
    rw [shk,if_neg hda] at hab
    subst b
    exact still_open hs (by have := gap.before;omega) (by omega) ho
  | @direct d j t f gap =>
    have hop : Hop M d j t := ⟨f,gap.pos,gap.size.le,gap.same⟩
    have := gap.size
    have := gap.before
    have := gap.pos
    have deep := f.deep_left gap.before gap.same (x+1) (by omega) (by omega)
    obtain ⟨a,hab,ha⟩ := hop.pull hs hx hy deep hc
    obtain ⟨val,op⟩ := ha.realize hs hv (by omega)
    rw [hx] at val op
    obtain ⟨eq,hn⟩ := hop.carry hs hv hab (by have := ha.earlier;omega) op
    exact ⟨val.trans eq,hn⟩
  | @more d j t s k u old gap next pos len size same ih =>
    have hop : Hop M (j+s) k u := ⟨next,pos,size,same⟩
    have hdep := anc0_e0_lt next.path hop.before.ne
    have off := (old.offset hs).1
    have base := (gap.same s (by omega)).1
    have hd := next.deep_left hop.before same (j+s+u) (by omega) le_rfl
    let D := entry M 0 (x+1) + (entry M 0 j - entry M 0 d)
    have endDepth : entry M 0 (j+s+u) ≤ D := by
      unfold D
      rw [Nat.add_assoc]
      rcases lt_or_eq_of_le len with h|h
      · have := (gap.same (s+u) h).1
        rw [hx,Nat.add_assoc]
        omega
      have drop := gap.drop
      rw [entry_col M (j+t)] at drop
      simp only [TRIO.collt] at drop
      rw [hx,Nat.add_assoc,h]
      omega
    rw [show entry M 0 (x+1) + (entry M 0 k - entry M 0 (d+s)) =
      D + (entry M 0 k - entry M 0 (j+s)) by unfold D;omega] at hc
    let z := j+s+u-1
    have hz : z+1 = j+s+u := by unfold z;omega
    obtain ⟨a,hab,hc'⟩ := hop.pull hs hz hy (hd.trans_le endDepth) hc
    have mid : (valuation (M.take (d+s+u+1))).v x = (valuation M).v a ∧
        topped (M.take (j+s+u)) a ≠ true := by
      rcases lt_or_eq_of_le len with h|h
      · have hd' : D = entry M 0 (z+1) := by
          have := (gap.same (s+u) h).1
          unfold D
          rw [hx,hz,Nat.add_assoc,Nat.add_assoc j]
          omega
        rw [hd'] at hc'
        have := gap.size
        obtain ⟨val,op⟩ := hc'.realize hs hv (by omega)
        rw [hz] at val op
        have sameV := (old.synced hs hv (s+u+1) (by omega) (s+u-1) (by omega)).2
        rw [show d+(s+u-1) = x by omega,show j+(s+u-1) = z by omega,
          ← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc] at sameV
        exact ⟨sameV.trans val,op⟩
      rw [Nat.add_assoc d,Nat.add_assoc j,h]
      exact ih (by omega : x+1 = d+t) (by omega : z+1 = j+t) hc'
    obtain ⟨val,op⟩ := hop.carry hs hv hab (by have := hc'.earlier;omega) mid.2
    exact ⟨mid.1.trans val,op⟩


end Broad


#print axioms Broad.Route.guard
#print axioms Broad.Route.parents
#print axioms Broad.Route.target
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
