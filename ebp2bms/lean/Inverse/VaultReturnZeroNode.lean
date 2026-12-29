import Inverse.VaultReturnZeroReturn

/-! # Descent through every bottom-zero child that precedes the first difference -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


structure ZeroNode (M : Mat) (rk : Bool → Nat → Nat) (x b i a u m l z' : Nat) : Prop
    extends ZeroTrack M rk x b i a u m z' where
  under : Anc0 M (x+l) (x+z')
  links : ZeroLinks M x b i a z'
  fail : ¬ LevelEnd M rk x b i a u m z'

theorem ZeroNode.next (H : Data M p) (hv : Prior M)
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
    (cur : ZeroNode M rk (d+s) (d+t+1) i a u m l z')
    (lo : ZeroChild M (d+s+z') (d+s+q)) (old : q < u)
    {A : List Nat} (ea : CL (M.take (d+s+u)) (d+s+z') = A ++ [d+s+q]) :
    ZeroNode M rk (d+s) (d+t+1) i a u m l q := by
  have pt := cur.toZeroTrack
  obtain ⟨_,_,br,src⟩ := (pt.resolve H hv ht h hh ctx rise eq last v hz gap slot cnt sharp cur.links).resolve_left cur.fail
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have := (mem_children lo.child).1
  have := pt.path.le
  have := pt.old
  have gd := pt.left.guard
  have pair := ZeroPair.make H.std gap f.before f.len f.size old lo
  obtain ⟨common,source⟩ := cnt.zero_common H hv ht h hh ctx rise eq last v gap slot high cur.under lo old
  obtain ⟨_,mem⟩ := cur.mem
  obtain ⟨_,prev⟩ := cur.prev
  have sm := pt.smaller.trans ((last.path.move last.toVisit).rank.trans_lt ctx.small)
  have rank := pt.smaller.trans_le (last.path.move last.toVisit).rank
  have lower : Broad.BelowRank M rk (rk true (a+z')) := by
    intro _ _ _ g mode j' lt small
    exact ctx.lower g mode j' lt (small.trans rank)
  have sharp' : Broad.Sharp M rk (rk true (a+z')) := by
    intro _ _ _ _ g lt small
    exact sharp g lt (small.trans rank)
  obtain ⟨D',F',tail⟩ := pair.tail H hv safe h hh sm f pt.path gd (fun nn lt => ctx.prior nn (lt.trans rank))
    lower sharp' pt.low pt.high common mem prev br.same ea
  have step := cnt.zero_path_continue H hv ht h hh ctx rise eq last v gap slot pt br pair tail pt.change
  have srcchild := v.start.child_inside H.std (by omega) old lo.child
  have hz' := (e2_of_col (v.start _ old)).trans (lo.zero H.std lo.child le_rfl)
  have hit : i+q ∈ CL M (i+z') := List.mem_filter.mpr ⟨srcchild,decide_eq_true (counted_zero hz')⟩
  have fail : ¬ LevelEnd M rk (d+s) (d+t+1) i a u m q := by
    intro end'
    obtain ⟨rfl,rfl⟩ := cnt.zero_path_no_follow H hv ht h hh ctx rise eq last v gap slot pt br pair tail
      end'.off end'.tie
    apply cur.fail
    obtain ⟨B,eb,_,ed,ef⟩ := tail.old
    refine ⟨fun path => end'.off (pair.continue_left H.std tail path end'.tie rfl),?_,
      fun out => ⟨(end'.finish out).1,fun sub => ?_⟩⟩
    · obtain ⟨D'',F'',e,_,fix⟩ := common.at_child H.std hv f.len f.size eb
      have st := Sibling.take (i:=d+t+1) H.std
      rw [o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 (mem_children (cl_mem_children mem)).2,
        (output h hh (by omega) sm).1,br.same,t2B,ed,ef,List.map_append,List.map_append,fix,
        List.map_singleton,List.map_singleton,end'.tie]
    have small := sub.trans (last.path.rank.trans_lt ctx.small)
    have prevI : Before M p rk (rk true (i+z')) := fun nn lt => ctx.prior nn ((lt.trans sub).trans_le last.path.rank)
    have srcChild : ZeroChild M (i+z') (i+q) := ⟨srcchild,pt.source.here,hz'⟩
    have up : entry M 1 (d+s+z') < entry M 1 (d+s+q) ↔ entry M 1 (i+z') < entry M 1 (i+q) := by
      have mid := v.start.middle pt.old
      rw [if_pos gd] at mid
      have both := v.start.middle old
      constructor
      · intro hi
        rw [if_pos (guard_child lo.child gd (pt.left.high.trans hi))] at both
        omega
      split at both <;> omega
    apply source.zero_lower H hv h hh small safe lo srcChild up prevI mem f.size src.same ed
    exact (end'.finish out).2 ((rank_at_child h hit).trans sub)
  rcases tail.advance_zero H h f slot v.start (by omega) br src pt pair step with low|⟨_,next,links⟩
  · exact (fail (low.end_at H hv ht h hh ctx rise eq last v hz gap slot cnt sharp
      (pt.path.trans (anc0_of_child lo.child)))).elim
  exact ⟨next,cur.under.trans (anc0_of_child lo.child),links,fail⟩


#print axioms ZeroNode.next
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
