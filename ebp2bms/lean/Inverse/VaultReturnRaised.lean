import Inverse.VaultReturnOnlyOutput

/-! # The only possible failure starts with a rise of the middle row

This holds for the edge towards the left difference, regardless of
the later edges, the depth, and the position of the right difference.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem Stage.zero_child (h : Ready M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (hc : c ∈ children M (d+s)) (hl : c < d+t)
    (hz : entry M 2 c = 0) (path : Anc0 M c (d+t)) :
    (valuation M).o (shk d (j-d) c) < (valuation (M.take (d+t+1))).o c := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := (mem_children hc).1
  have hm := (g.inserted (by omega : d ≤ d+s) hc hl).1
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ c by omega)
  rw [show shk d (j-d) (d+s) = j+s by rw [shk,if_pos (by omega)];omega] at hm
  rw [show shk d (j-d) (d+u) = j+u by rw [shk,if_pos (by omega)];omega] at hm ⊢
  have hn := ((g.same u (by omega)).2.2).symm.trans hz
  have cnt : Counted M (j+s) (j+u) := counted_zero hn
  have rank := (h.rank _ (by omega : j+s < M.length)).2.1 _ hm cnt.1 cnt.2
  exact sharp g (by omega : u < t) rank hn path

theorem OutputFailure.rise (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s)
    (hc : c ∈ children M (d+s)) (path : Anc0 M c (d+t)) :
    entry M 1 c = entry M 1 (d+s)+1 ∧ entry M 2 (d+s) = 0 := by
  obtain ⟨X,J⟩ := sInvXJ_std H.std.1 H.std.2
  have hp := (mem_children_iff.mp hc).2
  have hle := X.r1s _ _ hp
  have high : entry M 1 (d+s) < entry M 1 c := by
    by_contra! le
    have hz : entry M 2 c = 0 := by
      by_contra hn
      have eq := (J c _ hn hp).antisymm le
      have hb : col M c = bump M (d+s) := by
        rw [col_eq_entries,bump,X.r0p _ _ hp,eq]
        have := X.z2 c
        rw [show entry M 2 c = 1 by omega]
      exact (ctx.strict_bump H hv h hh sharp ⟨hc,hb⟩ path).ne bad.equal
    rcases lt_or_eq_of_le path.le with lt|eq
    · have rev := bad.toTieOrBad.propagate H hv ctx (zero_take hc hz lt) path le
      exact (ctx.zero_child h sharp hc lt hz path).ne rev
    subst c
    exact bad.toTieOrBad.direct H hv h hh ctx hc hz le
  refine ⟨by omega,?_⟩
  by_contra hn
  have := X.z2 (d+s)
  exact high.not_ge (X.loc.2.1 _ _ (by omega : entry M 2 (d+s) = 1) hc)

theorem OutputFailure.first (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (sharp : Sharp M rk (rk true (j+s)))
    (bad : OutputFailure M d j t s) :
    entry M 2 (j+s) = 0 ∧ ∃ c ∈ children M (d+s), Anc0 M c (d+t) ∧
      entry M 1 c = entry M 1 (d+s)+1 := by
  have := ctx.within
  have := ctx.window.before
  have := ctx.window.size
  obtain ⟨c,hc,path⟩ := child_toward bad.active (by omega) (by omega)
  obtain ⟨he,hz⟩ := bad.rise H hv h hh ctx sharp hc path
  exact ⟨((ctx.window.same s ctx.within).2.2).symm.trans hz,c,hc,path,he⟩

def RaisedCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Stage M p n rk d j t s true → Sharp M rk (rk true (j+s)) →
    entry M 2 (j+s) = 0 → ∀ c ∈ children M (d+s), Anc0 M c (d+t) →
      entry M 1 c = entry M 1 (d+s)+1 → ¬ OutputFailure M d j t s

theorem complete_of_raised (cases : RaisedCases) : Complete := by
  apply complete_of_active
  intro M p H hv ht rk n h hh d j t s ctx sharp bad
  obtain ⟨hz,c,hc,path,he⟩ := bad.first H hv h hh ctx sharp
  exact cases M p H hv ht rk n h hh d j t s ctx sharp hz c hc path he bad

#print axioms OutputFailure.rise
#print axioms complete_of_raised
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
