import Inverse.VaultReturnInnerEnd

/-! # The three possible ways for an inner comparison to reach the target -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {D F : List Nat} {l z' : Nat}

structure InnerOld (M : Mat) (a u : Nat) (P : List T) (w : T) : Prop where
  size : a+u < M.length
  win : Outrun (P ++ [w]) (kids (M.take (a+u)) a)
  slot : ∃ A c z' R, CL (M.take (a+u)) a = A ++ [c] ∧ A.length ≤ P.length ∧
    P ++ [w] = A.map (valuation M).o ++ z'::R ∧
    (valuation (M.take (a+u))).o c ≤ z' ∧ z' ≤ (valuation M).o c ∧
    (valuation (M.take (a+u))).o c < (valuation M).o c ∧ Tall ((valuation M).v a) z'


structure InnerNew (M : Mat) (a u : Nat) (P : List T) (w : T) : Prop where
  size : a+u < M.length
  win : Outrun (P ++ [w]) (kids (M.take (a+u)) a)
  extra : ∃ c R, CL M a = CL (M.take (a+u)) a ++ c::R ∧
    kids M a = kids (M.take (a+u)) a ++ ((c::R).map (valuation M).o) ∧
    LargeAt ((valuation M).v a) ((valuation M).o c) ∧ Anc0 M a (a+u)

def InnerCut (M : Mat) (i k a u : Nat) (P : List T) (w : T) :=
  BeforeCut M i k a u P w ∨ InnerNew M a u P w ∨ InnerOld M a u P w

theorem InnerEnd.cases_at (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true y)) (hr : rk true y < rk true n) (bot : entry M 2 y = 0)
    (last : LastRise M rk y B i k a L P w) (v : InnerEnd M y i a r u P) :
    InnerCut M i k a u P w := by
  have := v.before
  have := v.size
  have := v.long
  by_cases win : Outrun (P ++ [w]) (kids (M.take (a+u)) a)
  case neg =>
    exact .inl (last.inner_at_cut H hv h hh (by omega) hr prev v
      (last.path.absorbs H h hh prev hr bot).2.1 win)
  have size : a+u < M.length := by
    refine v.size.lt_of_ne ?_
    intro e
    rw [e,List.take_length] at win
    exact last.lost win
  have loss := win.pass last.lost (fun e he => (last.tall e he).2)
  right
  rcases gain_of_loss H.std hv (by omega : a < a+u) size loss with ⟨A,b,he,inc,_⟩|extra
  · right
    have len := congrArg List.length (v.rows u v.pos le_rfl)
    rw [Divergence.kids,he,List.length_map,List.length_map,List.length_append,List.length_singleton] at len
    have := v.bound
    obtain ⟨S,full,stable,_⟩ := extend H.std hv size.le he
    have miss := last.lost
    have win' := win
    rw [Divergence.kids,he,List.map_append,List.map_singleton,← stable] at win'
    rw [Divergence.kids,full,List.map_append,List.map_cons] at miss
    obtain ⟨z',R,er,below,above⟩ := win'.old_term miss (by simp;omega)
    exact ⟨size,win,A,b,z',R,he,by omega,er,below,above,inc,(last.tall z' (by rw [er];simp)).2⟩
  exact .inl ⟨size,win,extra⟩

def InnerCutCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  PriorSafe M → ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Broad.Stage M p n rk d j t s true → Broad.Sharp M rk (rk true (j+s)) →
  ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
  ∀ i k a L P w, LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w →
  ∀ r u, FinalReplay M (d+s) (j+s) (d+t+1) i a r u P →
    HeartGap M (d+s) a (r+1) u →
  ∀ m E, OldSlot M (d+s) (d+t+1) i k a u m E →
  ∀ l D F, CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F →
    entry M 1 (d+s+l) = entry M 1 (d+s)+1 →
  Anc0 M (d+s+m) (d+s+u) →
  ∀ z', ActivePath.ZeroNode M rk (d+s) (d+t+1) i a u m l z' →
    (∀ e, z' < e → ¬ ActivePath.ZeroNode M rk (d+s) (d+t+1) i a u m l e) →
    Outrun (kids (M.take (d+t+1)) (d+s+z')) (kids M (a+z')) →
    ∀ Q e, HighPivot M rk (a+z') (kids (M.take (d+t+1)) (d+s+z')) Q e →
      succ ((valuation M).v (a+z')) < lev e →
    InnerStart M (d+s+z') (d+t+1) (a+z') (u-z') →
    ∀ i' k' a' L' P' w', LastRise M rk (a+z') (Q ++ [e]) i' k' a' L' P' w' →
    ∀ r' t', InnerReplay M (a+z') i' a' r' t' →
    ∀ h', h' = min (u-z') t' → InnerEnd M (a+z') i' a' r' h' P' →
      InnerCut M i' k' a' h' P' w' → False

theorem complete_of_inner_cut (solve : InnerCutCases) : Complete := by
  apply complete_of_inner_pivot
  intro M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high on z' cur stop win Q e pivot gt
  obtain ⟨i',k',a',L',P',w',next⟩ := pivot.chase
  have prev := cur.smaller.trans_le (last.path.move last.toVisit).rank
  have prior : Before M p rk (rk true (a+z')) := fun nn sm => ctx.prior nn (sm.trans prev)
  have sm := prev.trans ctx.small
  have size := cur.right.guard.2.1
  obtain ⟨r',t',rep⟩ := next.inner_replay H.std hv h size sm
  obtain ⟨long,first⟩ := next.inner_long H h hh prior sm rep
  have init := cur.inner H.std hv safe cnt.frame (cnt.bounds H hv ht h hh ctx rise eq last v gap slot) pivot first
  obtain ⟨R,front⟩ := pivot.front
  have final := init.cut H hv ht safe h hh prior sm front pivot.high next rep long
  exact solve M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high on z' cur stop win Q e pivot gt init i' k' a' L' P' w' next r' t' rep _ rfl final
    (final.cases_at H hv h hh prior sm cur.right.here next)


#print axioms complete_of_inner_cut
#print axioms InnerEnd.cases_at
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
