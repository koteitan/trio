import Inverse.VaultReturnAfterCut

/-! # Two explicit alternatives for the first disagreement on the final return -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P B : List T} {w : T}

structure AfterCut (M : Mat) (x a r t : Nat) (P : List T) (w : T) : Prop where
  gap : HeartGap M x a (r+1) t
  win : Outrun (P ++ [w]) (kids (M.take (a+t)) a)
  gain : RowGain M a (a+t)

theorem LastRise.cases_at (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hy : y < M.length) (hr : rk true y < rk true n) (prev : Before M p rk (rk true y))
    (last : LastRise M rk y B i k a L P w) (v : FinalReplay M x y b i a r t P)
    (ge : (valuation M).v y ≤ (valuation M).v i) :
    BeforeCut M i k a t P w ∨ AfterCut M x a r t P w := by
  by_cases win : Outrun (P ++ [w]) (kids (M.take (a+t)) a)
  · have gap := v.finish.stop.resolve_left (by
      intro e
      rw [e,List.take_length] at win
      exact last.lost win)
    have loss := win.pass last.lost (fun e he => (last.tall e he).2)
    exact .inr ⟨gap,win,gain_of_loss H.std hv (by have := v.long;omega) gap.size loss⟩
  exact .inl (last.at_cut H hv h hh hy hr prev v ge win)

def FinalCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Stage M p n rk d j t s true → Sharp M rk (rk true (j+s)) →
  ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
  ∀ i k a L P w, LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w →
  ∀ r u, FinalReplay M (d+s) (j+s) (d+t+1) i a r u P →
    (BeforeCut M i k a u P w ∨ AfterCut M (d+s) a r u P w) → False

theorem complete_of_final_cases (cases : FinalCases) : Complete := by
  apply complete_of_last_rise
  intro M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last
  obtain ⟨r,u,v⟩ := last.replay H hv ht h hh ctx rise hz eq
  have ge := (last.path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.1
  have hy : j+s < M.length := by have := ctx.window.size;have := ctx.within;omega
  exact cases M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v
    (last.cases_at H hv h hh hy ctx.small ctx.prior v ge)


#print axioms LastRise.cases_at
#print axioms complete_of_final_cases
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
