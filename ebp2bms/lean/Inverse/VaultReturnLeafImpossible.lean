import Inverse.VaultReturnLeafSlot

/-! # Exclude a pair of first visible children even when their indices have just changed -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}

variable {P L : List T} {w : T}
set_option maxHeartbeats 1100000 in
theorem VisiblePair.impossible (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u)
    (f : VisiblePair M (d+s) a (d+t+1) u m) : False := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := f.left.old
  have := v.len
  have := v.long
  have hy : j+s < M.length := by omega
  have hl : d+t+1 < M.length := by omega
  have all := last.path.move last.toVisit
  have hr := all.rank.trans_lt ctx.small
  have prev : Before M p rk (rk true a) := fun nn h' => ctx.prior nn (h'.trans_le all.rank)

  have zero := (g.same s ctx.within).2.2.trans rise.bottom
  have := f.left.old
  obtain ⟨mid,high⟩ := Broad.VisiblePair.middle H hv h hh g ctx.within eq all prev hr f v.finish.toFit gap v.len hl
  have X := (sInvXJ_std H.std.1 H.std.2).1
  obtain ⟨leaf,bot,_⟩ := f.left.leaf
  have left : entry M 0 (d+s+u) = entry M 0 (d+s) + 2 := by
    rw [X.r0p _ _ (mem_children_iff.mp leaf).2,X.r0p _ _ (mem_children_iff.mp f.left.child).2]
  have dep : entry M 0 (a+u) = entry M 0 a + 2 := by
    have ch := (f.drop H.std v.finish.toFit gap).1
    rw [X.r0p _ _ (mem_children_iff.mp ch).2,X.r0p _ _ (mem_children_iff.mp f.child).2]
  obtain ⟨i',k',a',q,D,P',w',r',t',path,step,tail,replay,long,bound⟩ :=
    Broad.Chase.origin H.std hv h g rise ctx.small all left mid bot v.finish.toFit gap.size dep high
  obtain ⟨_,_,actual,short⟩ := Broad.Chase.replay H.std hv h g rise ctx.small path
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

  have row := leaf_slot H.std hv f.left.child f.left.high leaf bot
  obtain ⟨B,full⟩ := (path.move step).sublist
  have := replay.size
  have base := h.sub _ hy ((h.rank _ hy).1.trans ctx.small)
  have hi : i' < M.length := by omega
  have ot := h.sub _ hi ((h.rank _ hi).1.trans sm)
  have len := step.bound H.std hv replay (by omega : 0 < u+1) long v.len hl.le base ot path
  rw [← Nat.add_assoc,Divergence.kids,row,List.length_map,List.length_append,List.length_singleton] at len
  obtain ⟨head,target⟩ := f.left.target_next H hv ht zero mid (by simpa using rise.branch H.std hz)
    wide hl le sub full (step.tall _ (by simp : w' ∈ P' ++ [w'])).2.above row (by omega)

  obtain ⟨child,shift,bot'⟩ := replay.match_visible H.std f.left long mid
  have old := replay.toFit.forward_child H.std (by omega : m < t') f.left.child
  have high := (rise.branch H.std hz).copy H.std replay.toFit (by omega)
  obtain ⟨up,top⟩ := high.high _ old (by omega)
  have source : HighLeaf M i' (i'+m) (i'+u) := ⟨old,by omega,up,top,child,bot',by omega⟩
  have ed := leaf_slot H.std hv old up child bot'
  have same := congrArg List.length (replay.rows m (by have := (mem_children f.left.child).1;omega) (by omega))
  simp only [Divergence.kids,List.length_map] at same
  apply step.after_conflict H hv ht h hh prior sm source (by omega) shift ed (same.trans head) sub le target
  have := f.left.high
  have stable : (valuation (M.take (d+s+u+1))).v (d+s+m) = (valuation (M.take (d+t+1))).v (d+s+m) := by
    have mem := zero_take leaf bot (by omega : d+s+u < d+s+u+1)
    have ht' := index_fixed (Sibling.take (i:=d+t+1) H.std) (prior_part hv _)
      (by rw [List.length_take];omega : d+s+u+1 ≤ (M.take (d+t+1)).length) (c:=d+s+m)
      (by rw [List.take_take,min_eq_left v.len];exact List.ne_nil_of_mem mem)
    rw [List.take_take,min_eq_left v.len] at ht'
    exact ht'.symm
  have guard := le1_par1_up (le1_self (by omega : d+s < M.length))
    (par1_of_child (mem_children_iff.mp f.left.child).2 (by omega)) (mem_children f.left.child).2
  have valid := (hv _ hl).1.1.ot_v (d+s+m) (by rw [List.length_take];omega)
  have hlt := (replay.ge.trans step.ge).trans_lt sub
  have idx := Broad.Chase.index H.std hv h g rise ctx.small path (r:=r') (u:=u+1)
    (fun _ h' => replay.same _ (by omega)) (by omega) (by omega) (by omega) guard
    (by rw [← Nat.add_assoc,stable];exact hlt.le)
  rw [← Nat.add_assoc,← Nat.add_assoc,stable] at idx
  rw [idx]
  exact le_shf_self base ot replay.ge valid hlt.le

#print axioms VisiblePair.impossible
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
