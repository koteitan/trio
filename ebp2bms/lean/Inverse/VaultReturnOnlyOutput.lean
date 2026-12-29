import Inverse.VaultReturnNoWeight

/-! # A single output comparison suffices for the full correspondence

All sibling and return windows participate in the rank induction.
The strict part concerns only a zero bottom entry and a difference
inside the left subtree. There is no separate weight hypothesis.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



def ProperOutput (M : Mat) (d j t s : Nat) :=
  (valuation M).o (j+s) ≤ (valuation (M.take (d+t+1))).o (d+s) ∧
  (entry M 2 (j+s) = 0 → Anc0 M (d+s) (d+t) →
    (valuation M).o (j+s) < (valuation (M.take (d+t+1))).o (d+s))

def OutputStep (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) :=
  ∀ d j t s, Stage M p n rk d j t s true → Sharp M rk (rk true (j+s)) →
    ProperOutput M d j t s

theorem OutputStep.sharp {mode : Bool}
    (step : OutputStep M p n rk) (ctx : Stage M p n rk d j t s mode) :
    Sharp M rk (rk mode (j+s)) := by
  suffices ∀ r, r ≤ rk mode (j+s) → Sharp M rk r by
    intro _ _ _ _ g hs hl
    exact this _ le_rfl g hs hl
  intro r
  induction r with
  | zero => intro _ _ _ _ _ _ h;omega
  | succ r ih =>
    intro hr a b c u win hu small
    have next : Stage M p n rk a b c u true := by
      refine ⟨win,hu,by have := ctx.small;omega,?_,?_⟩
      · intro _ _ _ nn ht
        exact ctx.prior nn (by omega)
      intro _ _ _ g call k hk ht
      exact ctx.lower g call k hk (by omega)
    apply (step a b c u next ?_).2
    intro _ _ _ _ g hk ht
    exact ih (by omega) g hk (by omega)

theorem OutputStep.joint (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (step : OutputStep M p n rk) : Joint M p n rk := by
  intro d j t s
  constructor
  · intro ctx
    exact ctx.no_weight H hv h hh (step.sharp ctx)
  intro ctx bad
  exact bad.reverse.not_ge (step d j t s ctx (step.sharp ctx)).1

def OutputCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n → OutputStep M p n rk

theorem complete_of_output (cases : OutputCases) : Complete := by
  apply complete_of_joint
  intro M p H hv ht rk n h hh
  exact (cases M p H hv ht rk n h hh).joint H hv h hh

structure OutputFailure (M : Mat) (d j t s : Nat) : Prop extends TieOrBad M d j t s where
  failure : ¬ ProperOutput M d j t s
  active : Anc0 M (d+s) (d+t)

theorem Stage.failure (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (fail : ¬ ProperOutput M d j t s) :
    OutputFailure M d j t s := by
  have rev : (valuation (M.take (d+t+1))).o (d+s) ≤ (valuation M).o (j+s) :=
    le_of_not_gt fun lt => fail ⟨lt.le,fun _ _ => lt⟩
  have bad := ctx.tie_or_bad H hv h hh rev
  refine ⟨bad,fail,?_⟩
  by_contra hn
  apply fail
  refine ⟨?_,fun _ ha => (hn ha).elim⟩
  apply Chain.out H hv h hh ctx.window ctx.within ctx.small ctx.inside
  intro _ _ need
  exact (hn (ctx.window.left_path H.std ctx.within (ctx.need_path H hv h hh need))).elim

def ActiveCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Stage M p n rk d j t s true → Sharp M rk (rk true (j+s)) →
    ¬ OutputFailure M d j t s

theorem complete_of_active (cases : ActiveCases) : Complete := by
  apply complete_of_output
  intro M p H hv ht rk n h hh d j t s ctx sharp
  by_contra fail
  exact cases M p H hv ht rk n h hh d j t s ctx sharp (ctx.failure H hv h hh fail)

#print axioms complete_of_output
#print axioms complete_of_active
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
