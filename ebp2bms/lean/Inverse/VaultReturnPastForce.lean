import Inverse.VaultReturnPastStrict

/-! # Strict growth reaches a terminal index with the same strict inequality -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem PastNode.seek (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (hr : rk true a < rk true n) (start : z' ≤ l)
    (closed : ∀ q, z' ≤ q → q < u → Anc0 M (x+m) (x+q) → ¬ Anc0 M (x+q) (x+u))
    {mode : Bool} (diff : PastStrict M x b a l mode)
    (small : rk mode (a+l) < rk true a) :
    ∃ q, PastNode M x u m q ∧ entry M 2 (x+q) = 0 ∧ PastStrict M x b a q false ∧
      rk false (a+q) < rk true a ∧ (u = q+1 ∨ ¬ Anc0 M (x+m) (x+q+1)) := by
  have := f.gap.size
  have := f.inside
  have := f.len
  have := f.size
  have := (mem_children f.left).1
  induction num : rk mode (a+l) using Nat.strong_induction_on generalizing mode l with
  | _ num ih =>
    have := pt.old
    have := pt.path.le
    have growth := pt.growth f bound (small.trans hr) diff
    cases mode with
    | true =>
      obtain ⟨q,b,next,le,change,lt⟩ := pt.strict_output H hv h hh f bound (small.trans hr) diff
      exact ih _ (lt.trans_eq num) next (start.trans le) change (lt.trans small) rfl
    | false =>
      by_cases bot : entry M 2 (x+l) = 0
      case neg =>
        have := (sInvXJ_std H.std.1 H.std.2).1.z2 (x+l)
        have ne : m ≠ l := by
          rintro rfl
          have eq := bound.equal_index H.std hv f pt.path pt.old pt.nb f.seen
          exact (show (valuation (M.take b)).v (x+m) < (valuation M).v (a+m) from diff).ne eq
        obtain ⟨q,next,le,change,lt⟩ := pt.strict_bump H hv h f bound (small.trans hr) diff ne (by omega)
        exact ih _ (lt.trans_eq num) next (start.trans le) change (lt.trans small) rfl
      rcases lt_or_eq_of_le (by omega : l+1 ≤ u) with old|end'
      · by_cases sub : Anc0 M (x+m) (x+l+1)
        · obtain ⟨jump,left,nb,_,lt⟩ := pt.forward H hv h f growth bot old
          have next : PastNode M x u m (l+1) := ⟨sub,old,closed _ (by omega) old sub,nb⟩
          have pos := (pt.positive H.std f growth).2
          have zero : entry M 2 (a+l) = 0 := (e2_of_col (f.gap.same _ pt.old)).trans bot
          change (valuation (M.take b)).v (x+l) < (valuation M).v (a+l) at diff
          rw [left_jump H.std hv f.size (by omega) left,
            upgraded h (by omega) growth.small pos zero jump] at diff
          exact ih _ (lt.trans_eq num) next (by omega) (mode:=false) diff (lt.trans small) rfl
        exact ⟨l,pt,bot,diff,small,.inr sub⟩
      exact ⟨l,pt,bot,diff,small,.inl end'.symm⟩

theorem PastNode.force (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (pt : PastNode M x u m l)
    (fit : Fit M x a r u) (zero : entry M 2 a = 0)
    (hr : rk true a < rk true n) (off : ¬ Anc0 M (x+m) (x+u))
    {mode : Bool} (diff : PastStrict M x b a l mode)
    (small : rk mode (a+l) < rk true a) :
    ∃ q, PastStop M rk x b a u m q ∧ PastStrict M x b a q false := by
  obtain ⟨q,past,bot,lt,rank,tail⟩ := pt.seek H hv h hh f bound hr (Nat.zero_le _)
    (fun _ _ _ path ha => off (path.trans ha)) diff small
  by_cases e : u = q+1
  · have growth := past.growth f bound (rank.trans hr) lt
    exact ⟨q,⟨past,bot,.inl ⟨e,past.last_low H hv h hh f growth bot fit zero
      (past.rank H.std hv h.rank f.gap.same f.gap.size.le f.right bot) hr off e⟩⟩,lt⟩
  have old : q+1 < u := by have := past.old;omega
  have out := tail.resolve_left e
  exact ⟨q,⟨past,bot,.inr (past.outside H hv h f bound (past.growth f bound (rank.trans hr) lt)
    bot rank old out)⟩,lt⟩

theorem CountedSpan.active_branch (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (sharp : Broad.Sharp M rk (rk true (j+s))) :
    Anc0 M (d+s+m) (d+s+u) := by
  by_contra off
  have f := cnt.frame
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  have hr := (last.path.move last.toVisit).rank.trans_lt ctx.small
  have small := rank_at_child h f.right
  have start : PastNode M (d+s) u m m := by
    refine ⟨.refl _,slot.inside,off,?_⟩
    intro y hp e
    have := slot.inside
    have := f.len
    rw [par_take M 0 _ (by omega),(mem_children_iff.mp f.left).2] at hp
    cases hp
    rw [col_take M (by omega),bump_take M (by omega)] at e
    have := bump_e1 e
    have := (f.source.high _ f.left (by omega)).1
    omega
  have change : PastChange M rk (d+s) (d+t+1) a u m n true :=
    ⟨small.trans hr,slot.inc,slot.term.symm.trans_le slot.high⟩
  obtain ⟨q,stop⟩ := start.stop H hv h hh f bound v.finish.toFit last.heart.bottom hr off change small
  have strict := (stop.result H hv ht h hh ctx rise eq last v hz gap slot cnt sharp off).2
  obtain ⟨j',end',lt⟩ := start.force H hv h hh f bound v.finish.toFit last.heart.bottom hr off
    (mode:=true) strict small
  exact (show (valuation (M.take (d+t+1))).v (d+s+j') < (valuation M).v (a+j') from lt).ne
    (end'.result H hv ht h hh ctx rise eq last v hz gap slot cnt sharp off).1

def ActiveRaisedCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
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
  ∀ z', AllRaised M rk (d+s) (d+t+1) i a u m l z' → False

theorem complete_of_active_raised (solve : ActiveRaisedCases) : Complete := by
  apply complete_of_all_raised
  intro M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high
  exact solve M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high (cnt.active_branch H hv ht h hh ctx rise eq last v hz gap slot sharp)


#print axioms PastNode.force
#print axioms CountedSpan.active_branch
#print axioms complete_of_active_raised
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
