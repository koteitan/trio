import Inverse.VaultReturnCalls

/-! # Any failure gives a local strict reversal at a first difference

Take the least call rank at which the comparison fails. Include the
earlier sibling bounds from the outer induction. This leaves one
common set of obstructions for siblings and returns.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree
variable {M : Mat} {d j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {call : Bool}

structure Trial (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat)
    (d j t s : Nat) (call : Bool) : Prop where
  window : Split M d j t
  within : s < t
  small : rk call (j+s) < rk true n
  prior : Before M p rk (rk call (j+s))
  inside : Inside M d j t rk (rk call (j+s))
  cause : Context M p n rk d j t s call ∨
    (d = n ∧ Back M p n j rk ∧ ReturnGap M n j t ∧ rk call (j+s) ≤ rk true j)

theorem trial (ctx : Context M p n rk d j t s call) (H : Data M p) (hv : Prior M) :
    Trial M p n rk d j t s call := by
  obtain ⟨_,_,hl,hr⟩ := ctx.source
  exact ⟨ctx.split H.std hv,ctx.within,hl.trans_lt hr,ctx.previous,ctx.inside,.inl ctx⟩

structure WeightCase (M : Mat) (d j t s : Nat) : Prop where
  positive : entry M 1 (j+s) ≠ 0
  bottom : entry M 2 (j+s) = 1
  new : New M (j+s) (j+t)
  growth : (valuation (M.take (j+t))).v (j+s) < (valuation M).v (j+s)
  reverse : (valuation (M.take (d+t+1))).v (d+s) < (valuation M).v (j+s)

structure OutputCase (M : Mat) (d j t s : Nat) : Prop where
  growth : (valuation (M.take (j+t))).o (j+s) < (valuation M).o (j+s)
  equal : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s)
  need : Need ((valuation M).v (j+s)) (CL (M.take (j+t)) (j+s)).length
    (Divergence.kids (M.take (d+t+1)) (d+s)) (Divergence.kids M (j+s))
  reverse : (valuation (M.take (d+t+1))).o (d+s) < (valuation M).o (j+s)

def NoReversal (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) :=
  ∀ d j t s, (Trial M p n rk d j t s false → ¬ WeightCase M d j t s) ∧
    (Trial M p n rk d j t s true → ¬ OutputCase M d j t s)

theorem NoReversal.tests (no : NoReversal M p n rk) (H : Data M p) (hv : Prior M) :
    Tests M p n rk := by
  constructor
  · intro d j t s ctx h₁ h₂ hn hg
    exact le_of_not_gt (fun h => (no d j t s).1 (trial ctx H hv) ⟨h₁,h₂,hn,hg,h⟩)
  intro d j t s ctx hg he hn
  exact le_of_not_gt (fun h => (no d j t s).2 (trial ctx H hv) ⟨hg,he,hn,h⟩)

theorem NoReversal.returns (no : NoReversal M p n rk) (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true n)) : HardReturns M p n rk := by
  apply back_bound H hv h
  intro j t back gap sync
  have g := back.split gap sync
  have := back.smaller
  suffices ∀ r, r ≤ rk true j + 1 → Inside M n j t rk r by
    exact this _ le_rfl true 0 g.pos (by simp)
  intro r
  induction r with
  | zero => intro _ _ _ _ h;omega
  | succ r ih =>
    intro hle mode s hst hr
    have ctx : Trial M p n rk n j t s mode := by
      refine ⟨g,hst,by omega,?_,?_,.inr ⟨rfl,back,gap,by omega⟩⟩
      · intro _ _ _ nn small
        exact prev nn (by omega)
      intro b a ha small
      exact ih (by omega) b a ha (by omega)
    cases mode with
    | false =>
      apply Split.sub H hv h g hst ctx.small ctx.prior ctx.inside
      intro h₁ h₂ hn hg
      exact le_of_not_gt (fun hr => (no n j t s).1 ctx ⟨h₁,h₂,hn,hg,hr⟩)
    | true =>
      apply Split.out H hv h hh g hst ctx.small ctx.inside
      intro hg he hn
      exact le_of_not_gt (fun hr => (no n j t s).2 ctx ⟨hg,he,hn,hr⟩)

def LocalCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n → NoReversal M p n rk

theorem complete_of_local (checks : LocalCases) : Complete := by
  apply Cut.complete
  intro M p H hv ht rk n h hh
  have no := checks M p H hv ht rk n h hh
  have test := no.tests H hv
  exact ⟨test,no.returns H hv h hh (before H hv ht h hh test)⟩

#print axioms NoReversal.returns
#print axioms complete_of_local
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
