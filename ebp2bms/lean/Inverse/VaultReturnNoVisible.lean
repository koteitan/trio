import Inverse.VaultReturnVisibleConflict

/-! # An existing term cannot cross by acquiring its first argument alone -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {P L : List T} {E w : T}
set_option maxHeartbeats 1000000 in
theorem OldSlot.no_visible (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (empty : CL (M.take (a+u)) (a+m) = [])
    (fixed : (valuation (M.take (a+u))).v (a+m) = (valuation M).v (a+m)) : False := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := slot.inside
  have := v.len
  have := v.long
  have hy : j+s < M.length := by omega
  have hl : d+t+1 < M.length := by omega
  have all := last.path.move last.toVisit
  have hr := all.rank.trans_lt ctx.small
  have prev : Before M p rk (rk true a) := fun nn h' => ctx.prior nn (h'.trans_le all.rank)

  have lt := ((last.path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.1.trans_lt
    (strict_guard h last.heart.guard last.heart.before.ne' ((h.rank _ last.size).1.trans hr)))
  have abs := (all.absorbs H h hh ctx.prior ctx.small rise.bottom).2.2
  rw [eq] at lt abs
  have zero := (g.same s ctx.within).2.2.trans rise.bottom
  have f := slot.visible H.std hv h hh hr (rise.branch H.std hz) zero gap hl v lt abs empty fixed
  have := f.left.old
  obtain ⟨mid,high⟩ := f.middle H hv h hh g ctx.within eq all prev hr v.finish.toFit gap v.len hl
  have X := (sInvXJ_std H.std.1 H.std.2).1
  obtain ⟨leaf,bot,_⟩ := f.left.leaf
  have left : entry M 0 (d+s+u) = entry M 0 (d+s) + 2 := by
    rw [X.r0p _ _ (mem_children_iff.mp leaf).2,X.r0p _ _ (mem_children_iff.mp f.left.child).2]
  have dep : entry M 0 (a+u) = entry M 0 a + 2 := by
    have ch := (f.drop H.std v.finish.toFit gap).1
    rw [X.r0p _ _ (mem_children_iff.mp ch).2,X.r0p _ _ (mem_children_iff.mp f.child).2]
  obtain ⟨i',k',a',q,D,P',w',r',t',path,step,tail,replay,long,bound⟩ :=
    all.origin H.std hv h g rise ctx.small left mid bot v.finish.toFit gap.size dep high
  obtain ⟨_,_,actual,short⟩ := path.replay H.std hv h g rise ctx.small
  have := actual.toFit.maximal replay.same replay.size
  have wide : d+s+u+1 < d+t+1 := by omega
  have sm := path.rank.trans_lt ctx.small
  have sm' := step.smaller.trans sm
  have prior : Before M p rk (rk true i') := fun nn h' => ctx.prior nn (h'.trans_le path.rank)
  have pre : Before M p rk (rk true a') := fun nn h' => prior nn (h'.trans step.smaller)
  obtain ⟨e,he,em,ev⟩ := tail.guard_from (le1_self step.size)
  have le := (f.leaf_bound H hv h hh prev hr v.finish.toFit gap v.len hl he
    (bound.trans_eq em.symm)).trans_eq ev
  have sub := (tail.absorbs H h hh pre sm' step.next.bottom).2.1.trans_lt f.bound

  obtain ⟨A,row⟩ := slot.left
  obtain ⟨B,full⟩ := (path.move step).sublist
  have := replay.size
  have base := h.sub _ hy ((h.rank _ hy).1.trans ctx.small)
  have hi : i' < M.length := by omega
  have ot := h.sub _ hi ((h.rank _ hi).1.trans sm)
  have len := step.bound H.std hv replay v.finish.pos long.le v.len.le hl.le base ot path
  rw [Divergence.kids,row,List.length_map,List.length_append,List.length_singleton] at len
  obtain ⟨head,target⟩ := f.left.target H hv ht zero mid (by simpa using rise.branch H.std hz)
    wide hl le sub full (step.tall _ (by simp : w' ∈ P' ++ [w'])).2.above row (by omega)
  obtain ⟨D',ed,dl,opening,shift⟩ := replay.visible_source H.std hv f.left long mid row
  apply step.visible_conflict H hv ht h hh prior sm opening (by omega) shift ed (dl.trans head) sub le target
  have := f.left.high
  have stable := (slot.level H.std hv h hh hr (rise.branch H.std hz) zero gap v.len hl lt abs f.path fixed).2.2
  have guard := le1_par1_up (le1_self (by omega : d+s < M.length))
    (par1_of_child (mem_children_iff.mp f.left.child).2 (by omega)) (mem_children f.left.child).2
  have valid := (hv _ hl).1.1.ot_v (d+s+m) (by rw [List.length_take];omega)
  have hlt := (replay.ge.trans step.ge).trans_lt sub
  rw [path.index H.std hv h g rise ctx.small (r:=r') (fun _ h' => replay.same _ (by omega))
    (by omega) v.long (by omega) guard (by rw [stable];exact hlt.le),stable]
  exact le_shf_self base ot replay.ge valid hlt.le


#print axioms OldSlot.no_visible
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
