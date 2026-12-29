import Inverse.VaultReturnThinAdvance

/-! # Recover both subscript equalities after returning to the first middle level -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


set_option maxHeartbeats 1000000 in
theorem ThinTrack.resolve (H : Data M p) (hv : Prior M)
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
    (links : ThinLinks M (d+s) (d+t+1) i a z') :
    LevelEnd M rk (d+s) (d+t+1) i a u m z' ∨
    (z'+1 < u ∧ Anc0 M (d+s+z') (d+s+z'+1) ∧
      ThinBridge M (d+s) (d+t+1) a (d+s+z') (a+z') ∧
      ThinBridge M (d+s) (d+t+1) i (d+s+z') (i+z')) := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have := pt.path.le
  have := pt.old
  have := f.inside
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have := pt.left.high
  rcases (show entry M 1 (d+s)+1 ≤ entry M 1 (d+s+z') by omega).lt_or_eq with up|e
  · obtain ⟨br,src⟩ := links up
    have deep := pt.deep H hv h hh hr f br up
    rcases (show z'+1 ≤ u by omega).eq_or_lt with stop|lt
    · exact .inl (pt.end_here H hv ht h hh ctx rise eq last v gap slot cnt br deep stop.symm)
    exact .inr ⟨lt,pt.inside gap lt deep,br,src⟩
  have lev := pt.level H.std e.symm
  by_cases deep : Anc0 M (d+s+m) (d+s+z'+1)
  case neg =>
    have lt : z'+1 < u := by
      by_contra! le
      exact deep (lev.next_path H hv h hh hr v.finish.toFit last.heart.bottom f (by omega))
    exact .inl (lev.end_exit H hv ht h hh ctx rise eq last v hz gap slot cnt sharp pt.rank lt deep)
  have prev : Before M p rk (rk true a) := fun nn lt => ctx.prior nn (lt.trans_le path.rank)
  have ex := lev.copy H.std gap.same (by omega) gap.size.le (cl_mem_children f.right)
  have mid := (f.target.high _ ex.child (by omega)).1
  have upper := (ex.upper H hv ht h hh prev hr last.heart.bottom f.right mid
    (by omega) pt.smaller).trans_eq cnt.stable.target
  have zero := (ctx.window.same s ctx.within).2.2.trans rise.bottom
  obtain ⟨eq',same⟩ := lev.equal_sub H hv h hh hr zero f deep upper
  have br := ThinBridge.start H.std lev.parent ex.par (by omega) (by omega)
    pt.left.here pt.right.here same.symm
  rcases (show z'+1 ≤ u by omega).eq_or_lt with stop|lt
  · exact .inl (pt.end_here H hv ht h hh ctx rise eq last v gap slot cnt br deep stop.symm)
  refine .inr ⟨lt,pt.inside gap lt deep,br,?_⟩
  have src := lev.copy H.std v.start (by omega) (by omega) (cl_mem_children slot.first)
  obtain ⟨mid,top⟩ := v.source.high _ src.child (by omega)
  have inside := (v.start.ancestor lt.le (by omega : m ≤ z'+1) (v.start.depth lt)).mp deep
  have jump := src.jump H.std last.heart.zero mid top (by omega) inside
  have sm := pt.rank.trans (last.path.rank.trans_lt ctx.small)
  apply ThinBridge.start H.std lev.parent src.par (by omega) (by omega) pt.left.here pt.source.here
  rw [upgraded h (by omega) ((h.rank _ (by omega)).1.trans sm)
      (by have := par1_entry_lt src.par;omega) src.bot jump,eq',cnt.stable.source]

theorem ThinTrack.end_parent (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)

    (safe : PriorSafe M)
    (pt : ThinTrack M rk (d+s) (d+t+1) i a u m z')
    (bridge : ThinBridge M (d+s) (d+t+1) a (d+s+z') (a+z'))
    (src : ThinBridge M (d+s) (d+t+1) i (d+s+z') (i+z'))
    (lf : ThinFrame M (d+s) (d+t+1) a (r+1) u z')
    (tail : LevelTail M (d+s) (d+t+1) a u z' w' D' F')
    (tie : D' = [] → F' = [] → (valuation (M.take (d+t+1))).o (d+s+w') = (valuation M).o (a+w') →
      (valuation (M.take (d+t+1))).o (d+s+z') = (valuation M).o (a+z'))
    (end' : LevelEnd M rk (d+s) (d+t+1) i a u m w') : LevelEnd M rk (d+s) (d+t+1) i a u m z' := by
  obtain ⟨rfl,rfl⟩ := cnt.thin_no_follow H hv ht h hh ctx rise eq last v gap slot pt bridge lf tail
    end'.off end'.tie
  refine ⟨fun path => end'.off (lf.continue_left H.std tail path end'.tie rfl),
    tie rfl rfl end'.tie,fun off => ⟨(end'.finish off).1,fun sm => ?_⟩⟩
  obtain ⟨A,ea,_,ed,_⟩ := tail.old
  exact end'.lift_thin H hv ht h hh ctx rise eq last v gap slot cnt off lf.pos sm safe pt ea ed src.same.symm


#print axioms ThinTrack.resolve
#print axioms ThinTrack.end_parent
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
