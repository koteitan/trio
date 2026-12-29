import Inverse.VaultReturnChainRows

/-! # Joint induction over all comparisons below one output

The rank bound applies across windows. In particular one may compare
two grandchildren by starting a new window at their parents, even when
the original comparison started at unrelated ancestors.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


  {mode call : Bool}

def BelowRank (M : Mat) (rk : Bool → Nat → Nat) (r : Nat) :=
  ∀ {d j t}, Chain M d j t → Inside M d j t rk r

structure Stage (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat)
    (d j t s : Nat) (call : Bool) : Prop where
  window : Chain M d j t
  within : s < t
  small : rk call (j+s) < rk true n
  prior : Before M p rk (rk call (j+s))
  lower : BelowRank M rk (rk call (j+s))

theorem Stage.inside (ctx : Stage M p n rk d j t s mode) :
    Inside M d j t rk (rk mode (j+s)) := ctx.lower ctx.window

theorem Stage.desc (ctx : Stage M p n rk d j t s mode) (hu : u < t)
    (hr : rk call (j+u) < rk mode (j+s)) : Stage M p n rk d j t u call := by
  refine ⟨ctx.window,hu,hr.trans ctx.small,?_,?_⟩
  · intro _ _ _ nn h
    exact ctx.prior nn (h.trans hr)
  intro _ _ _ g b a ha h
  exact ctx.lower g b a ha (h.trans hr)

def Joint (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) :=
  ∀ d j t s, (Stage M p n rk d j t s false → ¬ WeightCase M d j t s) ∧
    (Stage M p n rk d j t s true → ¬ OutputCase M d j t s)

theorem Joint.induction (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (test : Joint M p n rk) (prev : Before M p rk r) (hr : r ≤ rk true n) :
    BelowRank M rk r := by
  induction r with
  | zero => intro _ _ _ _ _ _ _ h;omega
  | succ r ih =>
    have prev' : Before M p rk r := fun nn h => prev nn (by omega)
    have done : BelowRank M rk r := ih prev' (by omega)
    intro d j t g mode s hst small
    have ctx : Stage M p n rk d j t s mode := by
      refine ⟨g,hst,by omega,?_,?_⟩
      · intro _ _ _ nn h
        exact prev' nn (by omega)
      intro _ _ _ win b a ha h
      exact done win b a ha (by omega)
    cases mode with
    | false =>
      apply Chain.sub H hv h g hst ctx.small ctx.prior ctx.inside
      intro h₁ h₂ hn hg
      exact le_of_not_gt fun rev => (test d j t s).1 ctx ⟨h₁,h₂,hn,hg,rev⟩
    | true =>
      apply Chain.out H hv h hh g hst ctx.small ctx.inside
      intro hg he hn
      exact le_of_not_gt fun rev => (test d j t s).2 ctx ⟨hg,he,hn,rev⟩

theorem Trial.stage (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (test : Joint M p n rk) (ctx : Trial M p n rk d j t s mode) :
    Stage M p n rk d j t s mode :=
  ⟨Chain.base H.std ctx.window,ctx.within,ctx.small,ctx.prior,
    test.induction H hv h hh ctx.prior ctx.small.le⟩

def JointCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n → Joint M p n rk

theorem complete_of_joint (cases : JointCases) : Complete := by
  apply complete_of_local
  intro M p H hv ht rk n h hh d j t s
  have test := cases M p H hv ht rk n h hh
  exact ⟨fun ctx => (test d j t s).1 (ctx.stage H hv h hh test),
    fun ctx => (test d j t s).2 (ctx.stage H hv h hh test)⟩

#print axioms complete_of_joint
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
