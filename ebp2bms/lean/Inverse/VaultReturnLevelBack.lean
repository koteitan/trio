import Inverse.VaultReturnLevelExit

/-! # Return from a sibling comparison and propagate equality up the matched path -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

theorem LevelTrack.end_exit (H : Data M p) (hv : Prior M)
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
    (pt : LevelTrack M rk (d+s) (d+t+1) a u m z')
    (sub : rk true (i+z') < rk true i)
    (old : z'+1 < u) (out : ¬ Anc0 M (d+s+m) (d+s+z'+1)) :
    LevelEnd M rk (d+s) (d+t+1) i a u m z' := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have := pt.path.le
  have child := branch_boundary f.left pt.path (anc_between f.source.path _ (by omega) (by omega))
    (by omega) out
  have hr := (last.path.move last.toVisit).rank.trans_lt ctx.small
  have zero := (ctx.window.same s ctx.within).2.2.trans rise.bottom
  obtain ⟨run,left,right⟩ := pt.exit_index H hv h hh hr f zero last.heart.bottom old child
  have src := pt.copy H.std v.start (by omega) (by omega) (cl_mem_children slot.first)
  have next := (v.start.child_iff H.std (by omega) (by omega) old).mp child
  obtain ⟨mid,top⟩ := v.source.high _ next (by omega)
  have sm := last.path.rank.trans_lt ctx.small
  have up := src.forward H.std last.heart.zero next mid top
  obtain ⟨small,jump⟩ := src.rank_forward H.std h sm sub up (by omega)
  obtain ⟨z'',le,end'⟩ := index_trail_from H hv ht h hh ctx rise eq last v hz gap slot sharp
      (by omega) run next small
  have bound := end'.trail.bound
  refine ⟨fun ha => out (anc_between (pt.path.trans ha) _ (by omega) (by omega)),
    by rw [left,right,bound.eq],fun _ => ⟨fun same =>
      slot.after_exit H hv ht h hh ctx rise eq last v hz gap same (by omega) end',fun _ => ?_⟩⟩
  rw [left,(output h hh (by omega) (sub.trans sm)).1,empty_of_forward H.std up,jump]
  rcases bound.le.lt_or_eq with lt|e
  · exact (psi_lt_psi_z_iff.mpr (.inl lt)).le
  rw [e];exact le_rfl

theorem LevelTrack.end_parent (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)

    (pt : LevelTrack M rk (d+s) (d+t+1) a u m z')
    (lf : LevelFrame M (d+s) (d+t+1) a (r+1) u z')
    (tail : LevelTail M (d+s) (d+t+1) a u z' w' D' F')
    (sub : (valuation (M.take (d+t+1))).v (d+s+z') = (valuation (M.take (d+t+1))).v (d+s+m))
    (same : (valuation M).v (a+z') = (valuation (M.take (d+t+1))).v (d+s+z'))
    (old : z'+1 < u) (on : Anc0 M (d+s+z') (d+s+z'+1))
    (end' : LevelEnd M rk (d+s) (d+t+1) i a u m w') : LevelEnd M rk (d+s) (d+t+1) i a u m z' := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have := pt.path.le
  have hr := (last.path.move last.toVisit).rank.trans_lt ctx.small
  obtain ⟨rfl,rfl⟩ := cnt.no_follow H hv ht h hh ctx rise eq last v gap slot pt.toLevelPoint
    lf tail end'.off end'.tie
  refine ⟨fun path => end'.off (tail.continue_left H.std lf path end'.tie rfl),
    (tail.closed_eq H hv h hh (pt.smaller.trans hr) hr lf same end'.tie).symm,
    fun off => ⟨(end'.finish off).1,fun sm => ?_⟩⟩
  have src := pt.copy H.std v.start (by omega) (by omega) (cl_mem_children slot.first)
  obtain ⟨lev,inside⟩ := pt.copy_level H.std v.start (by omega) (by omega) (cl_mem_children slot.first)
    old on lf.left
  obtain ⟨mid,top⟩ := v.source.high _ src.child (by omega)
  have jump := src.jump H.std last.heart.zero mid top (by omega) (src.path.trans inside)
  have small := sm.trans (last.path.rank.trans_lt ctx.small)
  have prior : Before M p rk (rk true (i+z')) := fun nn lt =>
    ctx.prior nn ((lt.trans sm).trans_le last.path.rank)
  obtain ⟨A,ea,_,ed,_⟩ := tail.old
  apply end'.lift_row H hv ht h hh ctx rise eq last v gap slot cnt off lf.pos sm
    (lev.prior_row H hv ht (by omega)) _ ea ed
  · rw [upgraded h (by omega) ((h.rank _ (by omega)).1.trans small)
      (by have := par1_entry_lt src.par;omega) src.bot jump,sub,cnt.stable.source]
  intro mem
  have ch := cl_mem_children mem
  exact lev.sub H h hh prior ch ((h.rank _ (mem_children ch).2).1.trans (rank_at_child h mem)) small


#print axioms LevelTrack.end_exit
#print axioms LevelTrack.end_parent
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
