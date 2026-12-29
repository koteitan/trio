import Inverse.VaultReturnDirectSync

/-! # Iterating same-level returns after a first difference

Recenter a comparison at a common offset and move its right
endpoint to a child at the same level. The resulting common part
ends no later than the old left cut. Its evaluation agrees at
every matched prefix, also for arbitrarily many such moves.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



inductive Route (M : Mat) : Nat → Nat → Nat → Prop
  | base {d j t : Nat} (gap : Cut.Split M d j t) : Route M d j t
  | direct {d j t : Nat} (f : Immediate M d j) (gap : ReturnGap M d j t) : Route M d j t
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
  | base gap => exact gap.before
  | direct _ gap => exact gap.before
  | more _ _ next _ _ _ _ ih => have := (mem_children next.child).1;omega

theorem Route.offset (hs : standard M) (p : Route M d j t) :
    entry M 0 d ≤ entry M 0 j ∧ Aligned M d j t := by
  induction p with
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

theorem Chain.advance (hs : standard M) (hv : Prior M) (g : Chain M d j t)
    (hst : s < t) (next : Immediate M (j+s) k) :
    (s+(M.length-k) ≤ t ∧ Route M (d+s) k (M.length-k)) ∨
      ∃ u, s+u ≤ t ∧ Chain M (d+s) k u := by
  have dj := g.before
  have := (mem_children next.child).1
  have kl := (mem_children next.child).2
  have off := (g.route.offset hs).1
  have dep := anc0_e0_lt next.path (mem_children next.child).1.ne
  have hs' := (g.same s hst).1
  have cut (u) (hu : 0 < u) (len : s+u ≤ t) (size : k+u < M.length)
      (he : Aligned M (j+s) k u)
      (hd : TRIO.collt (col M (k+u)) (translateCol M (j+s) k u) ∨
            col M (k+u) = translateCol M (j+s) k u)
      (last : s+u = t ∨ TRIO.collt (col M (k+u)) (translateCol M (j+s) k u)) :
      Chain M (d+s) k u := by
    have route : Route M (d+s) k u := .more g.route g.toReturnGap next hu len size.le he
    refine ⟨⟨by omega,hu,size,(route.offset hs).2,?_⟩,hs,route,route.synced hs hv⟩
    rcases lt_or_eq_of_le len with hlt|eq
    · have hdrop := last.resolve_left hlt.ne
      have old := g.same (s+u) hlt
      simp only [← Nat.add_assoc] at old
      rw [entry_col M (k+u)] at hdrop ⊢
      simp only [TRIO.collt] at hdrop ⊢
      obtain ⟨_,_,_⟩ := old
      omega
    have old := g.drop
    rw [← eq,← Nat.add_assoc,entry_col M (j+s+u)] at old
    rw [entry_col M (k+u)] at hd ⊢
    simp only [TRIO.collt,translateCol,Prod.mk.injEq,← Nat.add_assoc] at hd old ⊢
    omega
  by_cases h : Aligned M (j+s) k (M.length-k)
  · by_cases hl : s+(M.length-k) ≤ t
    · exact .inl ⟨hl,.more g.route g.toReturnGap next (by omega) hl (by omega) h⟩
    have he : Aligned M (j+s) k (t-s) := fun a ha => h a (by omega)
    exact .inr ⟨t-s,by omega,cut _ (by omega) (by omega) (by omega) he
      (next.raw_return hs (by omega) (by omega) (by omega) he) (.inl (by omega))⟩
  obtain ⟨u,gap⟩ := (next.compare hs).resolve_left h
  by_cases hl : s+u ≤ t
  · exact .inr ⟨u,hl,cut u gap.pos hl gap.size gap.same (.inl gap.drop) (.inr gap.drop)⟩
  have := gap.size
  have he : Aligned M (j+s) k (t-s) := fun a ha => gap.same a (by omega)
  exact .inr ⟨t-s,by omega,cut _ (by omega) (by omega) (by omega) he
    (next.raw_return hs (by omega) (by omega) (by omega) he) (.inl (by omega))⟩

#print axioms Chain.advance
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
