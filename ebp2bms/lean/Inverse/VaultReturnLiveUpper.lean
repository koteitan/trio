import Inverse.VaultReturnLiveGuard

/-! # Compare previous calls under the path invariant -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {e : Nat}
namespace ActivePath


theorem AllRaised.block (cur : AllRaised M rk x b i a u m l z')
    (jump : upg M (a+q) = some k) (hp : par M 1 (a+q) = some p)
    (bot : entry M 2 (x+q) = 0) (diff : PastStrict M x b a q false)
    (end' : u = q+1) (low : p < a+z') : p ≤ a := by
  have := cur.old
  have path := cur.active
  rw [end'] at path
  exact (cur.protectedPath q (by omega) (by omega) path bot _ _ jump hp low).resolve_right
    (fun le => le.not_gt diff)

theorem AllRaised.direct_upper (H : Data M p) (hv : Prior M)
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
    (on : Anc0 M (d+s+m) (d+s+u))
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (child : d+s+u ∈ children M (d+s+z'))
    {mode : Bool} (pt : PastNode M (d+s) u m q) (gt : z' < q)
    (sm : rk mode (a+q) < rk true a) :
    ¬ PastStrict M (d+s) (d+t+1) a q mode := by
  intro bad
  have f := cnt.frame
  have := cur.more
  have := f.len
  have := f.size
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  have hr := (last.path.move last.toVisit).rank.trans_lt ctx.small
  obtain ⟨t',past,bot,lt,rank,end'⟩ := pt.seek H hv h hh f bound hr gt
    (fun _ le old _ => direct_closed child le old) bad sm
  have := past.path.le
  have := past.old
  have end' := end'.resolve_right (fun neg => neg (anc_between on _ (by omega) (by omega)))
  have sub := (gap.same.ancestor past.old.le (by omega : z' ≤ t') (gap.same.depth past.old)).mp
    (anc_between cur.active _ (by omega) (by omega))
  have := cur.old
  exact past.terminal H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on bot lt rank end'
    (fun _ _ jump hp => cur.block jump hp bot lt end' (cur.target.direct_guard H.std gap cur.old (by omega) child sub end' jump hp))

theorem AllRaised.bump_upper (H : Data M p) (hv : Prior M)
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
    (on : Anc0 M (d+s+m) (d+s+u))
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (rise' : RisingCall M rk (d+s) (d+t+1) a u n z' q)
    (nil : CL (M.take (d+s+u)) (d+s+q) = [])
    (child : d+s+u ∈ children M (d+s+q))
    {mode : Bool} (pt : PastNode M (d+s) u m w') (gt : q < w')
    (sm : rk mode (a+w') < rk true a) :
    ¬ PastStrict M (d+s) (d+t+1) a w' mode := by
  intro bad
  have f := cnt.frame
  have := cur.more
  have := f.len
  have := f.size
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  have hr := (last.path.move last.toVisit).rank.trans_lt ctx.small
  obtain ⟨t',past,bot,lt,rank,end'⟩ := pt.seek H hv h hh f bound hr gt
    (fun _ le old _ => direct_closed child le old) bad sm
  have := past.path.le
  have := past.old
  have end' := end'.resolve_right (fun neg => neg (anc_between on _ (by omega) (by omega)))
  have := cur.old
  exact past.terminal H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on bot lt rank end'
    (fun _ _ jump hp => cur.block jump hp bot lt end' (RisingCall.direct_parent H.std gap rise' cur nil child end' bot jump hp))



end ActivePath

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
run_cmd do
  Lean.Elab.Command.liftCoreM <| ActivePathTransport.recheck [
    ``AllRaised.no_bump,
    ``AllRaised.direct_win,
    ``AllRaised.direct_high]
namespace ActivePath

theorem AllRaised.previous_upper (H : Data M p) (hv : Prior M)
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
    (on : Anc0 M (d+s+m) (d+s+u))
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (pt : RisingCall M rk (d+s) (d+t+1) a u n z' q)
    (index : RisingIndex M rk (d+s) (d+t+1) a u n z' q)
    (ch : d+s+u ∈ children M (d+s+q)) (past : PastNode M (d+s) u m w') (lt : z' < w')
    (sm : rk true (a+w') < rk true a) :
    (valuation M).o (a+w') ≤ (valuation (M.take (d+t+1))).o (d+s+w') := by
  by_contra! gt
  have f := cnt.frame
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  have hr := (last.path.move last.toVisit).rank.trans_lt ctx.small
  have close (e) (lo : z' < e) (old : e < u)
      (_ : Anc0 M (d+s+m) (d+s+e)) (ha : Anc0 M (d+s+e) (d+s+u)) :
      (valuation M).v (a+e) ≤ (valuation (M.take (d+t+1))).v (d+s+e) := by
    have eq' : e = q := by
      have under := anc0_par ha (by omega) (mem_children_iff.mp ch).2
      by_contra ne
      have := (anc0_par under (by omega) (mem_children_iff.mp pt.child).2).le
      omega
    subst e
    exact (cur.no_bump H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on pt index ch).2.le
  obtain ⟨e,node,zero,diff,rank,last'⟩ := past.seek_except H hv h hh f bound hr lt
    close (mode:=true) gt sm
  have := node.path.le
  have := node.old
  have end' := last'.resolve_right (fun neg => neg (anc_between on _ (by omega) (by omega)))
  have := cur.old
  exact node.terminal H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on zero diff rank end'
    (fun _ _ jump hp => cur.block jump hp zero diff end' (RisingCall.direct_parent H.std gap pt cur index.empty ch end' zero jump hp))


end ActivePath

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
run_cmd do
  Lean.Elab.Command.liftCoreM <| ActivePathTransport.recheck [
    ``AllRaised.choose_bump]


namespace ActivePath

set_option maxHeartbeats 950000 in
theorem RisingOutput.active (H : Data M p) (hv : Prior M)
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
    (on : Anc0 M (d+s+m) (d+s+u))
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (pt : RisingCall M rk (d+s) (d+t+1) a u n z' q)
    (out : RisingOutput M rk (d+s) (d+t+1) a u n z' q)
    {A : List Nat} (row : MatchedRow M (d+s) (d+t+1) a u q e A D' F') :
    Anc0 M (d+s+e) (d+s+u) := by
  by_contra off
  have f := cnt.frame
  have := pt.old
  have := f.len
  have := f.size
  have := gap.size
  have := (mem_children pt.child).1
  have leaf := RisingCall.off_leaf H.std cur pt row off (by omega)
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have oc := cl_mem_children (show d+s+e ∈ CL (M.take (d+s+u)) (d+s+q) by simp [row.old])
  obtain ⟨low,lim⟩ := mem_children oc
  rw [List.length_take] at lim
  have mem : a+e ∈ CL M (a+q) := by simp [row.right]
  obtain ⟨sub,_,nb⟩ := row.child (cur.path.trans (anc0_of_child pt.child))
  have start : PastNode M (d+s) u m e := ⟨sub,by omega,off,nb⟩
  have sm := (rank_at_child h mem).trans ((rank_at_child h out.seen).trans cur.smaller)
  have diff := (RisingOutput.motion H hv ht h hh ctx rise eq last v gap slot cnt cur pt out row).resolve_left off
  obtain ⟨w',past,bot,lt,rank,end'⟩ := start.seek H hv h hh f bound hr le_rfl (by
    intro k le old _
    exact direct_closed leaf (by omega) (by omega)) (mode:=true) diff sm
  have := past.old
  have := past.path.le
  have end' := end'.resolve_right (fun neg => neg (anc_between on _ (by omega) (by omega)))
  apply past.terminal H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on bot lt rank end'
  intro w p' jump hp
  rcases (RisingCall.leaf_parent H.std gap pt cur leaf end' jump hp).lt_or_eq with le|rfl
  · exact cur.block jump hp bot lt end' le
  have old := past.old
  have left := anc_between pt.path (d+s+w') (by omega) (by omega)
  have right := (gap.same.ancestor old.le (by omega : q ≤ w') (gap.same.depth old)).mp left
  have ex : ExitPoint M (d+s+z') (d+s+q) (d+s+w') := ⟨pt.child,left,
    gap.same.pull_parent H.std old (by omega) gap.size.le hp,bot⟩
  obtain ⟨mid,top⟩ := cur.all _ pt.child (by omega)
  have read := left_jump H.std hv f.size (by omega)
    (ex.jump H.std cur.left.here mid top (by omega) (by rw [end'] at pt;exact pt.path))
  obtain ⟨ch,mid',_⟩ := RisingCall.peer H.std f pt cur
  have zero := (e2_of_col (gap.same _ old)).trans bot
  have other : ExitPoint M (a+z') (a+q) (a+w') := ⟨ch,right,hp,zero⟩
  have prev := cur.smaller.trans_le path.rank
  have hi := other.upper H hv ht h hh (fun nn sm => ctx.prior nn (sm.trans prev))
    (prev.trans ctx.small) cur.right.here out.seen mid' (by omega)
    (bottom_rank H.std hv h.rank out.seen right (by omega) zero)
  exact ((show (valuation (M.take (d+t+1))).v (d+s+w') < (valuation M).v (a+w') from lt).not_ge
    (hi.trans_eq (out.same.symm.trans read.symm))).elim



end ActivePath

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
run_cmd do
  Lean.Elab.Command.liftCoreM <| ActivePathTransport.recheck [
    ``RisingOutput.pair,
    ``BumpChoice.lower_choice]

#print axioms ActivePath.RisingOutput.pair
#print axioms ActivePath.BumpChoice.lower_choice
#print axioms ActivePath.AllRaised.choose_bump
#print axioms ActivePath.AllRaised.direct_high
#print axioms ActivePath.AllRaised.direct_win
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
