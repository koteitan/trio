import Inverse.VaultReturnThinReturn

/-! # Any remaining obstruction has a second child raising both rows -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


set_option maxHeartbeats 1100000 in
theorem ThinTrack.close (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (pt : ThinTrack M rk (d+s) (d+t+1) i a u m z')
    (links : ThinLinks M (d+s) (d+t+1) i a z')
    (safe : PriorSafe M) : LevelEnd M rk (d+s) (d+t+1) i a u m z' := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have := slot.pos
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  suffices ∀ N z', u ≤ N+z' → ThinTrack M rk (d+s) (d+t+1) i a u m z' →
      ThinLinks M (d+s) (d+t+1) i a z' → LevelEnd M rk (d+s) (d+t+1) i a u m z' by
    exact this u z' (by omega) pt links
  intro N
  induction N with
  | zero => intro j' len t';have := t'.old;omega
  | succ N ih =>
    intro q len cur guards
    rcases cur.resolve H hv ht h hh ctx rise eq last v hz gap slot cnt sharp guards with
      solved|⟨lt,on,bridge,src⟩
    · exact solved
    have := cur.path.le
    have seen := child_of_grand (Sibling.take (i:=d+s+u) H.std)
      (by rw [entry_take M 2 (by omega),cur.left.here.1] : entry (M.take (d+s+u)) 2 (d+s+q) = 0)
      (anc0_to_take on (by omega)) (by rw [List.length_take];omega)
    obtain ⟨_,cl⟩ := cur.mem
    obtain ⟨_,cr⟩ := cur.prev
    have lf := thin_frame H hv safe h hh ctx.prior ctx.lower sharp ctx.small
      (cur.smaller.trans_le path.rank).le cl cr f (by omega) cur.old cur.left.here cur.right.here
      (List.ne_nil_of_mem seen) bridge.same.symm cur.low cur.high
    obtain ⟨w',D',F',tail,tie⟩ := lf.tail H hv h hr (cur.smaller.trans hr) hh bridge.same.symm
    have step := cnt.thin_continue H hv ht h hh ctx rise eq last v gap slot cur bridge lf tail cur.change
    apply cur.end_parent H hv ht h hh ctx rise eq last v gap slot cnt safe bridge src lf tail tie
    rcases tail.advance_thin H h f slot v.start (by omega) bridge src cur lf step with low|⟨later,next,ln⟩
    · obtain ⟨A,ea,_,_,_⟩ := tail.old
      obtain ⟨lc,_,_⟩ := lf.left.old H.std (show d+s+w' ∈ CL (M.take (d+s+u)) (d+s+q) by simp [ea])
      exact low.end_at H hv ht h hh ctx rise eq last v hz gap slot cnt sharp (cur.path.trans (anc0_of_child lc))
    exact ih w' (by omega) next ln

theorem CountedSpan.second_high (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (safe : PriorSafe M)
    (high : entry M 1 (d+s+l) = entry M 1 (d+s)+1)
    (old : l+1 < u) : entry M 2 (d+s+l+1) = 1 := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have := (sInvXJ_std H.std.1 H.std.2).1.z2 (d+s+l+1)
  by_contra bad
  have bot : entry M 2 (d+s+l+1) = 0 := by omega
  obtain ⟨lc,rc,lt,_⟩ := cnt.tail.grands H.std f high
  have src := lc.copy H.std v.start (by omega) (by omega) lt v.source
  have mem : i+l ∈ CL M (i+m) := List.mem_filter.mpr ⟨src.leaf,decide_eq_true (counted_zero src.zero)⟩
  have pt := cnt.track H hv h high
  obtain ⟨A,_,er,ed,_⟩ := cnt.tail.old
  have cur : ThinTrack M rk (d+s) (d+t+1) i a u m l :=
    ⟨pt.path,lt,pt.smaller,(rank_at_child h mem).trans (rank_at_child h slot.first),pt.suffixPath,
     pt.low,pt.high,pt.change,
     ThinAbove.start H.std lc.par (by omega) (thin_of_first H.std lc.zero bot),
     ThinAbove.start H.std rc.par (by omega) (thin_of_first H.std rc.zero
       ((e2_of_col (gap.same _ old)).trans bot)),
     ThinAbove.start H.std src.par (by omega) (thin_of_first H.std src.zero
       ((e2_of_col (v.start _ old)).trans bot)),⟨_,by rw [ed];simp⟩,⟨_,by rw [er];simp⟩⟩
  have links : ThinLinks M (d+s) (d+t+1) i a l := by intro gt;omega
  exact cnt.no_end H hv ht h hh ctx rise eq last v hz gap slot high
    (cur.close H hv ht h hh ctx rise eq last v hz gap slot cnt sharp links safe)

def SecondHighCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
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
    GrandInner M (d+s) (d+t+1) a u m l → l+1 < u →
    entry M 1 (d+s+l) < entry M 1 (d+s+l+1) → entry M 2 (d+s+l+1) = 1 → False

theorem complete_of_second_high (solve : SecondHighCases) : Complete := by
  apply complete_of_prefix_rising
  intro M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high inner old up
  exact solve M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high inner old up
    (cnt.second_high H hv ht h hh ctx rise eq last v hz gap slot sharp safe high old)


#print axioms ThinTrack.close
#print axioms CountedSpan.second_high
#print axioms complete_of_second_high
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
