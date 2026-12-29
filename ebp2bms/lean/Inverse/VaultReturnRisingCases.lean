import Inverse.VaultReturnLevelInduction

/-! # A failure must raise the middle row again below the high grandchild -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

theorem CountedSpan.no_end (H : Data M p) (hv : Prior M)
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
    (end' : LevelEnd M rk (d+s) (d+t+1) i a u m l) : False := by
  have f := cnt.frame
  have := f.inside
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  obtain ⟨lc,_,old,_⟩ := cnt.tail.grands H.std f high
  have := (mem_children lc.leaf).1
  have bad := fun ch => cnt.no_tie H hv ht h hh ctx rise eq last v hz gap slot ch end'.tie
  have nil : F = [] := by
    by_contra ne
    obtain ⟨j',ch,_⟩ := (cnt.tail.after_equal H.std hv f end'.tie ne).resolve_left end'.off
    exact bad ch
  subst F
  have nil : D = [] := by
    have no := cnt.tail.tail end'.tie
    cases D with
    | nil => rfl
    | cons e D => exact (no (.inl ⟨_,_,rfl⟩)).elim
  subst D
  obtain ⟨A,ea,_,ed,_⟩ := cnt.tail.old
  have off : ¬ Anc0 M (d+s+m) (d+s+u) := by
    intro on
    obtain ⟨e,he,ha⟩ := child_toward on (by omega) (by omega)
    have le : d+s+l ≤ e := le_of_not_gt fun lt =>
      not_anc_sib he lc.leaf lt.ne (anc_between ha _ lt.le (by omega))
    have bot := zero_after H.std lc.top lc.leaf lc.zero he le
    rcases ha.le.lt_or_eq with lt|rfl
    · obtain ⟨B,eb⟩ := last_on_path (zero_take he bot lt) ha
      have ex : e = d+s+l := by simpa using congrArg List.getLast? (eb.symm.trans ea)
      exact end'.off (ex ▸ ha)
    exact bad he
  have src := lc.copy H.std v.start (by omega) (by omega) old v.source
  have hr := last.path.rank.trans_lt ctx.small
  have sm := (last.path.move last.toVisit).rank.trans_lt ctx.small
  have prev : Before M p rk (rk true i) := fun nn lt => ctx.prior nn (lt.trans_le last.path.rank)
  have lower := end'.lift_row H hv ht h hh ctx rise eq last v gap slot cnt off slot.pos (rank_at_child h slot.first)
    (prior_raised_row H hv ht (by omega) src.child (by have := src.mid;omega) src.top)
    (fun mem => grand_upper H hv ht h hh prev hr last.heart.zero slot.first src.mid mem src.same src.zero)
    ea ed cnt.stable.source
  apply (end'.finish off).1
  rw [cnt.tail.closed_eq H hv h hh sm f cnt.stable.target end'.tie]
  exact (slot.sub.trans_eq slot.term).antisymm lower

theorem CountedSpan.must_rise (H : Data M p) (hv : Prior M)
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
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (inner : GrandInner M (d+s) (d+t+1) a u m l) :
    entry M 1 (d+s+l) < entry M 1 (d+s+l+1) := by
  by_contra! lo
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  obtain ⟨lc,_,old,_⟩ := cnt.tail.grands H.std f high
  have src := lc.copy H.std v.start (by omega) (by omega) old v.source
  have mem : i+l ∈ CL M (i+m) := List.mem_filter.mpr ⟨src.leaf,decide_eq_true (counted_zero src.zero)⟩
  have level : Level M (d+s+l) := ⟨lc.zero,fun _ ch =>
    (child_mid H.std (cl_mem_children inner.left) ch (mem_children ch).1).trans lo⟩
  have pt := cnt.track H hv h high
  exact cnt.no_end H hv ht h hh ctx rise eq last v hz gap slot high (pt.close H hv ht h hh ctx rise eq last v hz gap slot cnt
    sharp level inner.same.le ((rank_at_child h mem).trans (rank_at_child h slot.first)))

def RisingCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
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
    GrandInner M (d+s) (d+t+1) a u m l → l+1 < u →
    entry M 1 (d+s+l) < entry M 1 (d+s+l+1) → False



theorem complete_of_rising_cases (remaining : RisingCases) : Complete := by
  apply complete_of_deep_cases
  intro M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high inner old
  exact remaining M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high
    inner old (cnt.must_rise H hv ht h hh ctx rise eq last v hz gap slot high sharp inner)


#print axioms CountedSpan.no_end
#print axioms CountedSpan.must_rise
#print axioms complete_of_rising_cases
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
