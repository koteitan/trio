import Inverse.VaultReturnBroadInduction

/-! # Use the stronger induction to exclude all active low branches -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L P : List T} {w E : T} {l : Nat}

structure ClosedSpan (M : Mat) (rk : Bool → Nat → Nat) (x b a u l : Nat) : Prop
    extends LowSpan M rk x b a u l where
  outside : ¬ Anc0 M (x+l) (x+u)
  stopped : ¬ Anc0 M (a+l) (a+u)
  grew : (valuation (M.take (a+u))).o (a+l) < (valuation M).o (a+l)
  sync : Synced M (x+l) (a+l) (u-l)
  same : Aligned M (x+l) (a+l) (u-l)
  guard : StrictTransfer M (x+l) (a+l) (u-l)
  trace : Traceable M (x+l) (a+l) (u-l)

theorem LowSpan.closed (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (f : LowSpan M rk (d+s) (d+t+1) a u l) :
    ClosedSpan M rk (d+s) (d+t+1) a u l := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := slot.inside
  have := v.len
  have := v.long
  have := f.old
  have := gap.size
  have := v.finish.before
  have hl : d+t+1 < M.length := by omega
  have br : HighBranch M (d+s) (d+t+1-1) := rise.branch H.std hz
  have path := last.path.move last.toVisit
  have ch := slot.left_child
  have mid := (br.high _ ch (by omega)).1
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have full := read_prefix H.std hv (by omega : d+s+m < d+t+1) (mem_children ch).1 hl.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))
  have tr := Broad.Chase.transfer H.std hv g ctx.within path (eq.trans full)
  have maps (q) (pos : 1 < q) (len : q ≤ u) :
      BranchStep M (d+s) a q ((valuation (M.take (d+t+1))).v (d+s)) ((valuation M).v a) := by
    have first := first_child rise.child
    have hi := (br.high _ first (by omega)).1
    have short := high_read H.std hv (by omega : d+s+q ≤ M.length) pos first (by omega)
    rw [← full,← eq] at short
    rw [← eq]
    exact Broad.Chase.branchStep H.std hv h g rise ctx.small path (r:=r+1) (fun _ h' => gap.same _ (by omega))
      (by have := gap.size;omega) pos short
  obtain ⟨_,q,qa,map⟩ := maps _ v.long le_rfl
  rw [show q = a-(d+s) by omega] at map
  have guard : StrictTransfer M (d+s+l) (a+l) (u-l) := f.transfer H.std hv gap v.finish.before br v.len tr map
  have sync := f.synced gap v.len hl maps
  have trace : Traceable M (d+s+l) (a+l) (u-l) := Broad.LowSpan.traceable hv g path (rise.branch H.std hz) rise.bottom last.heart.bottom
    (by omega) gap map f
  have no : ¬ Anc0 M (d+s+l) (d+s+u) := by
    intro anc
    have cut := f.active v.finish.before gap anc
    have bot := (cut.same 0 cut.pos).2.2.trans f.zero
    have start : Broad.Start M (d+s+l) (a+l) (u-l) := ⟨cut,bot,f.zero,by
      rw [show d+s+l+(u-l) = d+s+u by omega];exact anc,
      by rw [gap.same.depth f.old];omega,sync,guard,trace⟩
    have chain : Broad.Chain M (d+s+l) (a+l) (u-l) := ⟨cut,H.std,.restart start,sync⟩
    have small := f.smaller.trans_le path.rank
    have lt := sharp chain (by omega : 0 < u-l) small f.zero start.path
    rw [show d+s+l+(u-l) = d+s+u by omega] at lt
    exact f.rev.not_gt (lt.trans_le (prior_le H.std hv (by omega) v.len hl))
  exact ⟨f,no,mt (high_ancestor gap f.old) no,f.change.resolve_left no,sync,f.aligned gap,guard,trace⟩


#print axioms LowSpan.closed
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
