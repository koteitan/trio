import Inverse.VaultReturnFlatStep

/-! # A failed comparison under the raised column and its two copies -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


structure DeepNode (M : Mat) (rk : Bool → Nat → Nat) (x b i a u m l z' : Nat) : Prop
    extends LevelTrack M rk x b a u m z' where
  under : Anc0 M (x+l) (x+z')
  rank : rk true (i+z') < rk true i
  mem : ∃ q, x+z' ∈ CL (M.take b) q
  prev : ∃ q, a+z' ∈ CL (M.take (a+u)) q
  fail : ¬ LevelEnd M rk x b i a u m z'

structure DeepInside (M : Mat) (rk : Bool → Nat → Nat) (x b i a u m l z' : Nat) : Prop
    extends DeepNode M rk x b i a u m l z' where
  more : z'+1 < u
  on : Anc0 M (x+z') (x+z'+1)
  sub : (valuation (M.take b)).v (x+z') = (valuation (M.take b)).v (x+m)
  same : (valuation (M.take b)).v (x+z') = (valuation M).v (a+z')
  source : (valuation (M.take b)).v (x+z') = (valuation M).v (i+z')

theorem CountedSpan.deep_start (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (high : entry M 1 (d+s+l) = entry M 1 (d+s)+1) :
    DeepNode M rk (d+s) (d+t+1) i a u m l l := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  obtain ⟨lc,_,lt,_⟩ := cnt.tail.grands H.std f high
  have src := lc.copy H.std v.start (by omega) (by omega) lt v.source
  have mem : i+l ∈ CL M (i+m) := List.mem_filter.mpr ⟨src.leaf,decide_eq_true (counted_zero src.zero)⟩
  obtain ⟨_,_,er,ed,_⟩ := cnt.tail.old
  exact ⟨cnt.track H hv h high,.refl _,(rank_at_child h mem).trans (rank_at_child h slot.first),
    ⟨_,by rw [ed];simp⟩,⟨_,by rw [er];simp⟩,cnt.no_end H hv ht h hh ctx rise eq last v hz gap slot high⟩

theorem DeepNode.inside (H : Data M p) (hv : Prior M)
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
    (node : DeepNode M rk (d+s) (d+t+1) i a u m l z') : DeepInside M rk (d+s) (d+t+1) i a u m l z' := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have := node.path.le
  have := node.old
  have pt := node.toLevelTrack
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have prev : Before M p rk (rk true a) := fun nn lt => ctx.prior nn (lt.trans_le path.rank)
  have ex := pt.copy H.std gap.same (by omega) gap.size.le (cl_mem_children f.right)
  have mid := (f.target.high _ ex.child (by omega)).1
  have upper := (ex.upper H hv ht h hh prev hr last.heart.bottom f.right mid
    (by omega) pt.smaller).trans_eq cnt.stable.target
  have lt : z'+1 < u := by
    by_contra! le
    exact node.fail (pt.stop_general H hv ht h hh ctx rise eq last v gap slot cnt upper (by omega))
  have deep : Anc0 M (d+s+m) (d+s+z'+1) := by
    by_contra off
    exact node.fail (pt.end_exit H hv ht h hh ctx rise eq last v hz gap slot cnt sharp node.rank lt off)
  have zero := (ctx.window.same s ctx.within).2.2.trans rise.bottom
  obtain ⟨eq',same⟩ := pt.equal_sub H hv h hh hr zero f deep upper
  refine ⟨node,lt,pt.inside gap lt deep,eq',same.symm,?_⟩
  have src := pt.copy H.std v.start (by omega) (by omega) (cl_mem_children slot.first)
  obtain ⟨mid,top⟩ := v.source.high _ src.child (by omega)
  have inside := (v.start.ancestor lt.le (by omega : m ≤ z'+1) (v.start.depth lt)).mp deep
  have jump := src.jump H.std last.heart.zero mid top (by omega) inside
  have sm := node.rank.trans (last.path.rank.trans_lt ctx.small)
  rw [upgraded h (by omega) ((h.rank _ (by omega)).1.trans sm)
      (by have := par1_entry_lt src.par;omega) src.bot jump,eq',cnt.stable.source]

theorem DeepNode.common (H : Data M p) (hv : Prior M)
    (_ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)

    (high : entry M 1 (d+s+l) = entry M 1 (d+s)+1)
    (node : DeepNode M rk (d+s) (d+t+1) i a u m l z')
    (lo : FlatChild M (d+s+z') (d+s+q)) (old : q < u) :
    LeadingEq M (d+s) (d+t+1) a z' q ∧ LeadingEq M (d+s) (d+t+1) i z' q := by
  have f := cnt.frame
  have g := ctx.window
  have := f.len
  have := f.size
  have := f.before
  have := gap.size
  have := last.heart.before
  have := last.path.road.1.le
  have := g.before
  have := (mem_children lo.child).1
  obtain ⟨lc,_,_,_⟩ := cnt.tail.grands H.std f high
  have := node.under.le
  have bot := lo.zero H.std lo.child le_rfl
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have sm := last.path.rank.trans_lt ctx.small
  have zero := (g.same s ctx.within).2.2.trans rise.bottom
  have start := first_child rise.child
  have mid := (f.source.high _ start (by omega)).1
  have root := high_read H.std hv (by omega : d+s+(q+1) ≤ M.length) (by omega) start (by omega)
  have full := high_read H.std hv (by omega : d+s+(t+1-s) ≤ M.length) (by omega) start (by omega)
  rw [show d+s+(t+1-s) = d+t+1 by omega] at full
  rw [← full,← eq] at root
  have link := Broad.Chase.branchStep H.std hv h g rise ctx.small path (r:=r+1)
    (fun _ h' => gap.same _ (by omega)) (by omega) (by omega) root
  have src := Broad.Chase.branchStep H.std hv h g rise ctx.small last.path (r:=r)
    (fun _ h' => v.start _ (by omega)) (by omega) (by omega) root
  obtain ⟨_,le,abs⟩ := path.absorbs H h hh ctx.prior ctx.small rise.bottom
  obtain ⟨_,le',abs'⟩ := last.path.absorbs H h hh ctx.prior ctx.small rise.bottom
  rw [eq] at link src le abs le' abs'
  have pa := h.sub _ last.size ((h.rank _ last.size).1.trans hr)
  have pi := h.sub _ (by omega : i < M.length) ((h.rank _ (by omega)).1.trans sm)
  have common := lc.inner_common H.std hv node.under lo.child bot f.source f.size (by omega) (by omega) f.before zero link pa le abs
    cnt.stable.above
  have back := lc.inner_common H.std hv node.under lo.child bot f.source f.size (by omega) (by omega) (by omega) zero src pi le' abs'
    (last.ge.trans_lt cnt.stable.above)
  exact ⟨common,back⟩


#print axioms DeepNode.inside
#print axioms DeepNode.common
#print axioms CountedSpan.deep_start
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
