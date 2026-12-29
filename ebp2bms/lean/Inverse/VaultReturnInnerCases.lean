import Inverse.VaultReturnGrandTrail

/-! # The remaining comparison is internal to a pair of high grandchildren -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l : Nat}

set_option maxHeartbeats 850000 in
theorem OldSlot.after_exit (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (same : (valuation M).o (i+m) = (valuation M).o (a+m))
    (lt : m < l)
    (f : BumpEnd M p n rk (d+s) (d+t+1) i a (r+1) u q l) : False := by
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have frame := f.frame
  have := gap.size
  have := frame.inside
  have leaf : d+s+u ∈ children M (d+s+l) ∧ entry M 2 (d+s+u) = 0 := by
    rcases f.shape with child|leaf
    · have prev : Before M p rk (rk true a) := fun nn h' => ctx.prior nn (h'.trans_le path.rank)
      exact ((slot.direct_gain H hv h hh last v gap child frame.size frame.source hr prev).ne same).elim
    exact leaf
  apply VisiblePair.impossible H hv ht h hh ctx rise eq last v hz gap (m:=l)
  have visible := f.visible H hv h hh hr leaf
  have opening := slot.opened H.std hv lt (f.zero_left H.std hv leaf)
  obtain ⟨e,T',he,big,ord⟩ := slot.next_large H hv last v gap frame.size opening same
  have mem : e ∈ CL M a := by simp [he]
  have prev : Before M p rk (rk true a) := fun nn h' => ctx.prior nn (h'.trans_le path.rank)
  obtain ⟨high,top⟩ := large_shape H h hh prev hr last.size last.heart.bottom mem big
  obtain ⟨child,hidden⟩ := v.finish.hidden H.std hv opening
  have late := first_new H.std hv child (by omega : a+l < a+u) gap.size.le le_rfl
    (by rw [List.take_length];exact he : CL (M.take M.length) a = CL (M.take (a+u)) a ++ e::T')
  have ch := cl_mem_children mem
  have col' := t_child_col (sInvXJ_std H.std.1 H.std.2).1 (mem_children_iff.mp ch).2
    (mem_children ch).2 top high child late
  have mid := (frame.target.high _ child (by omega)).1
  have sub := frame.toIndexSlot.equal H.std hv h hr frame.source frame.target frame.len frame.size
    gap.size frame.base f.balance
  have above := (opening.above H.std hv v.len frame.size).trans_le ord
  rw [sub] at above
  have ident := first_at_full H hv h hh hr ctx.lower path.rank child mid (by omega) gap.size hidden
    (frame.small.trans hr) he col' above
  subst e
  exact visible mem ord


theorem CountedSpan.inner (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (high : entry M 1 (d+s+l) = entry M 1 (d+s)+1)
    (sharp : Broad.Sharp M rk (rk true (j+s))) :
    GrandInner M (d+s) (d+t+1) a u m l := by
  rcases cnt.fork H hv ht h hh ctx rise eq last v hz gap slot high with inner|⟨old,child⟩
  · exact inner
  have hr := (last.path.move last.toVisit).rank.trans_lt ctx.small
  have zero := (ctx.window.same s ctx.within).2.2.trans rise.bottom
  obtain ⟨rfl,rfl,exit,run⟩ := cnt.exit H hv h hh hr high zero last.heart.bottom old child
  obtain ⟨lc,_,_,_⟩ := cnt.tail.grands H.std cnt.frame high
  have := (mem_children lc.leaf).1
  have := last.heart.before
  have := gap.size
  have := cnt.frame.before
  have src := lc.copy H.std v.start (by omega) (by omega) (by omega) v.source
  have next := (v.start.child_iff H.std (by omega) (by omega) old).mp child
  have sm := last.path.rank.trans_lt ctx.small
  obtain ⟨small,jump⟩ := src.ranked_jump H.std h sm last.heart.zero v.source slot.first next old
  obtain ⟨z',le,end'⟩ := index_trail_from H hv ht h hh ctx rise eq last v hz gap slot sharp
      (by omega) run next small
  have same := cnt.exit_eq H hv h hh ctx rise eq last v gap slot exit jump end'.trail.bound
  exact (slot.after_exit H hv ht h hh ctx rise eq last v hz gap same (by omega) end').elim

def InnerCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Broad.Stage M p n rk d j t s true → Broad.Sharp M rk (rk true (j+s)) →
  ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
  ∀ i k a L P w, LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w →
  ∀ r u, FinalReplay M (d+s) (j+s) (d+t+1) i a r u P →
    HeartGap M (d+s) a (r+1) u →
  ∀ m E, OldSlot M (d+s) (d+t+1) i k a u m E →
  ∀ l D F, CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F →
    entry M 1 (d+s+l) = entry M 1 (d+s)+1 →
    GrandInner M (d+s) (d+t+1) a u m l → False


theorem complete_of_inner_cases (remaining : InnerCases) : Complete := by
  apply complete_of_high_cases
  intro M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high
  exact remaining M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high
    (cnt.inner H hv ht h hh ctx rise eq last v hz gap slot high sharp)


#print axioms CountedSpan.inner
#print axioms complete_of_inner_cases
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
