import Inverse.VaultReturnZeroTrack

/-! # The first unmatched column ends a bottom-zero path or leaves an internal comparison -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem ZeroTrack.end_here (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)

    (pt : ZeroTrack M rk (d+s) (d+t+1) i a u m z')
    (bridge : ZeroBridge M (d+s) (d+t+1) a (d+s+z') (a+z'))
    (deep : Anc0 M (d+s+m) (d+s+z'+1))
    (stop : u = z'+1) : LevelEnd M rk (d+s) (d+t+1) i a u m z' := by
  subst u
  have f := cnt.frame
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have sm := pt.smaller.trans hr
  have rank := pt.smaller.trans_le path.rank
  have prev : Before M p rk (rk true (a+z')) := fun nn lt => ctx.prior nn (lt.trans rank)
  have sub := bridge.same.symm
  have := f.len
  have := f.size
  have := gap.size
  have st := Sibling.take (i:=d+t+1) H.std
  have cons := consistent st.1 st.2
  have good := (hv _ f.size).1.1
  have xl : d+s+z' < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have ll := o_cl_eq cons good xl
  have rr := (output h hh (by omega : a+z' < M.length) sm).1
  have le := pt.high
  rw [ll,rr,sub] at le
  have eq' : t2B ((valuation (M.take (d+t+1))).v (d+s+z')) (valuation (M.take (d+t+1)))
      (CL (M.take (d+t+1)) (d+s+z')) ≤ t2B ((valuation M).v (a+z')) (valuation M) (CL M (a+z')) := by
    rw [sub]
    exact le_of_not_gt (fun gt => le.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,gt⟩)))
  have active (on : Anc0 M (d+s+z') (d+s+z'+1)) :
      d+s+z'+1 ∈ CL (M.take (d+t+1)) (d+s+z') :=
    child_of_grand st (by rw [entry_take M 2 (by omega),pt.left.here])
      (anc0_to_take on (by omega)) (by rw [List.length_take];omega)
  have out : ¬ Anc0 M (a+z') (a+z'+1) := by
    intro on
    have right := child_of_grand H.std pt.right.here on (by omega)
    have here := high_ancestor gap pt.old on
    have first := active here
    have fl : InnerFloor M (d+s) (d+t+1) a z' :=
      ⟨first,right,(counted_floor cons good first).trans eq',sub,f.size⟩
    have child := cl_mem_children (child_of_grand H.std pt.left.here here (by omega))
    by_cases low : entry M 1 (d+s+z'+1) ≤ entry M 1 (d+s+z')
    · obtain ⟨b,gd,lt,mid,gt⟩ := cnt.zero_path_guard H hv ht h hh ctx rise eq last v gap slot
        bridge pt.old pt.path child (flat_zero H.std pt.left.here low child) (cl_mem_children right) low
      exact gt.not_ge (fl.low H hv h hh prev sm gd lt mid)
    apply fl.no_rise H hv h hh prev sm pt.right.here (lt_of_not_ge low)
    have X := (sInvXJ_std H.std.1 H.std.2).1
    have := X.r0p _ _ (mem_children_iff.mp child).2
    have := X.r0p _ _ (mem_children_iff.mp (cl_mem_children right)).2
    have := X.r1s _ _ (mem_children_iff.mp child).2
    have := gap.same.depth pt.old
    have := gap.same.base gap.pos (by omega)
    have := bridge.offset
    have dr := gap.drop
    rw [entry_col M (a+(z'+1))] at dr
    simp only [heartCol,TRIO.collt,← Nat.add_assoc] at dr
    split at dr <;> omega
  rw [children_nil_next out] at eq' le
  refine ⟨?_,pt.high.antisymm ?_,fun off => (off deep).elim⟩
  · intro on
    have gt := (z_lt_psi _ _ _).trans_le ((counted_floor cons good (active on)).trans eq')
    exact lt_irrefl z gt
  rw [ll,rr,sub,children_nil_next out]
  exact psi_le_psi_arg (z_le _)

theorem ZeroTrack.resolve (H : Data M p) (hv : Prior M)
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
    (pt : ZeroTrack M rk (d+s) (d+t+1) i a u m z')
    (links : ZeroLinks M (d+s) (d+t+1) i a z') :
    LevelEnd M rk (d+s) (d+t+1) i a u m z' ∨
    (z'+1 < u ∧ Anc0 M (d+s+z') (d+s+z'+1) ∧
      ZeroBridge M (d+s) (d+t+1) a (d+s+z') (a+z') ∧
      ZeroBridge M (d+s) (d+t+1) i (d+s+z') (i+z')) := by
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
  have br := ZeroBridge.start H.std lev.parent ex.par (by omega) (by omega)
    pt.left.here pt.right.here same.symm
  rcases (show z'+1 ≤ u by omega).eq_or_lt with stop|lt
  · exact .inl (pt.end_here H hv ht h hh ctx rise eq last v gap slot cnt br deep stop.symm)
  refine .inr ⟨lt,pt.inside gap lt deep,br,?_⟩
  have src := lev.copy H.std v.start (by omega) (by omega) (cl_mem_children slot.first)
  obtain ⟨mid,top⟩ := v.source.high _ src.child (by omega)
  have inside := (v.start.ancestor lt.le (by omega : m ≤ z'+1) (v.start.depth lt)).mp deep
  have jump := src.jump H.std last.heart.zero mid top (by omega) inside
  have sm := pt.rank.trans (last.path.rank.trans_lt ctx.small)
  apply ZeroBridge.start H.std lev.parent src.par (by omega) (by omega) pt.left.here pt.source.here
  rw [upgraded h (by omega) ((h.rank _ (by omega)).1.trans sm)
      (by have := par1_entry_lt src.par;omega) src.bot jump,eq',cnt.stable.source]


#print axioms ZeroTrack.resolve
#print axioms ZeroTrack.end_here
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
