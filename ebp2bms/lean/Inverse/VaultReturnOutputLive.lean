import Inverse.VaultReturnOutputEdge

/-! # The last visible bottom-zero child contains the difference -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {e : Nat}

set_option maxHeartbeats 600000 in
theorem RisingCall.leaf_parent (hs : standard M) (gap : HeartGap M x a r u)
    (pt : RisingCall M rk x b a u n z' q)
    (cur : AllRaised M rk x b i a u m l z')
    (leaf : x+u ∈ children M (x+q)) (last : u = t+1)
    (jump : upg M (a+t) = some k) (hp : par M 1 (a+t) = some p) : p ≤ a ∨ p = a+z' := by
  have := gap.size
  have xl := (mem_children leaf).2
  have := pt.old
  have := cur.old
  have := (mem_children pt.child).1
  have old : t < u := by omega
  have path := anc_between pt.path (x+t) (by omega) (by omega)
  have peer := (gap.same.ancestor old.le (by omega : q ≤ t) (gap.same.depth old)).mp path
  obtain ⟨mid,top⟩ := cur.all _ pt.child (by omega)
  have pc := gap.same.child_inside hs gap.size.le pt.old pt.child
  have X := (sInvXJ_std hs.1 hs.2).1
  have := X.r0p _ _ (mem_children_iff.mp pc).2
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := gap.same.depth pt.old
  have drop := gap.drop
  rw [entry_col M (a+u)] at drop
  simp only [TRIO.collt,heartCol] at drop
  have depth : entry M 0 k ≤ entry M 0 (a+q)+1 := by
    by_cases e : k = a+t+1
    · rw [show k = a+u by omega];omega
    have lt := upg_climb_e0 jump e
    rw [show a+t+1 = a+u by omega] at lt;omega
  by_cases small : entry M 0 k ≤ entry M 0 (a+z')
  · exact .inl (cur.right.shallow_parent hs ((anc0_of_child pc).trans peer) small (by omega) jump hp)
  obtain ⟨b',hb,_,col',_⟩ := upg_spec jump
  rw [hp] at hb
  cases hb
  have := e0_of_col col'
  have sub := anc0_of_par _ _ _ _ hp
  have parent := anc0_total sub peer
  have ne : p ≠ a+q := by
    rintro rfl
    exact par1_e2_ne_one X.loc.2.1 hp ((e2_of_col (gap.same _ pt.old)).trans top)
  have up := parent.resolve_right (fun h => by have := anc0_e0_lt h ne.symm;omega)
  have eq : p = a+z' := anc0_eq_of_e0 sub ((anc0_of_child pc).trans peer)
    (by have := anc0_e0_lt up ne;omega)
  exact .inr eq

theorem RisingCall.off_leaf (hs : standard M)
    (cur : AllRaised M rk x b i a u m l z') (pt : RisingCall M rk x b a u n z' q)
    {A : List Nat} (row : MatchedRow M x b a u q e A D F)
    (off : ¬ Anc0 M (x+e) (x+u)) (size : x+u < M.length) :
    x+u ∈ children M (x+q) := by
  have := pt.old
  have top := (cur.all _ pt.child (by omega)).2
  obtain ⟨lc,ll,zl⟩ := old_zero hs top (show x+e ∈ CL (M.take (x+u)) (x+q) by simp [row.old])
  obtain ⟨j,hj,sub⟩ := child_toward pt.path (by omega) size
  have le : x+e ≤ j := le_of_not_gt fun lt =>
    not_anc_sib hj lc lt.ne (anc_between sub _ lt.le (by omega))
  have bot := zero_after hs top lc zl hj le
  rcases sub.le.lt_or_eq with lt|rfl
  · obtain ⟨B,eb⟩ := last_on_path (zero_take hj bot lt) sub
    have ex : j = x+e := by simpa using congrArg List.getLast? (eb.symm.trans row.old)
    exact (off (ex ▸ sub)).elim
  exact hj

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
  have leaf := pt.off_leaf H.std cur row off (by omega)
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
  have diff := (out.motion H hv ht h hh ctx rise eq last v gap slot cnt cur pt row).resolve_left off
  obtain ⟨w',past,bot,lt,rank,end'⟩ := start.seek H hv h hh f bound hr le_rfl (by
    intro k le old _
    exact direct_closed leaf (by omega) (by omega)) (mode:=true) diff sm
  have := past.old
  have := past.path.le
  have end' := end'.resolve_right (fun neg => neg (anc_between on _ (by omega) (by omega)))
  apply past.terminal H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on bot lt rank end'
  intro w p' jump hp
  rcases pt.leaf_parent H.std gap cur leaf end' jump hp with le|rfl
  · exact le
  have old := past.old
  have left := anc_between pt.path (d+s+w') (by omega) (by omega)
  have right := (gap.same.ancestor old.le (by omega : q ≤ w') (gap.same.depth old)).mp left
  have ex : ExitPoint M (d+s+z') (d+s+q) (d+s+w') := ⟨pt.child,left,
    gap.same.pull_parent H.std old (by omega) gap.size.le hp,bot⟩
  obtain ⟨mid,top⟩ := cur.all _ pt.child (by omega)
  have read := left_jump H.std hv f.size (by omega)
    (ex.jump H.std cur.left.here mid top (by omega) (by rw [end'] at pt;exact pt.path))
  obtain ⟨ch,mid',_⟩ := pt.peer H.std f cur
  have zero := (e2_of_col (gap.same _ old)).trans bot
  have other : ExitPoint M (a+z') (a+q) (a+w') := ⟨ch,right,hp,zero⟩
  have prev := cur.smaller.trans_le path.rank
  have hi := other.upper H hv ht h hh (fun nn sm => ctx.prior nn (sm.trans prev))
    (prev.trans ctx.small) cur.right.here out.seen mid' (by omega)
    (bottom_rank H.std hv h.rank out.seen right (by omega) zero)
  exact ((show (valuation (M.take (d+t+1))).v (d+s+w') < (valuation M).v (a+w') from lt).not_ge
    (hi.trans_eq (out.same.symm.trans read.symm))).elim


#print axioms RisingOutput.active
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
