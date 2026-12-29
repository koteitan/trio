import Inverse.VaultReturnLowSegment

/-! # Reduce the index branch to a synchronized lower-rank output comparison -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure LowCut (M : Mat) (p n : Nat) (rk : Bool → Nat → Nat) (x b a r u m l : Nat) : Prop where
  frame : LowFrame M p n rk x b a r u m
  witness : LowWitness M rk x b a u m l
  same : Aligned M (x+l) (a+l) (u-l)
  sync : Synced M (x+l) (a+l) (u-l)
  active : Anc0 M (x+l) (x+u) →
    ReturnGap M (x+l) (a+l) (u-l) ∧ ¬ Route M (x+l) (a+l) (u-l)

variable {L P : List T} {w E : T} {z : Nat}
set_option maxHeartbeats 1000000 in
theorem LowIndex.cut (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u)
    (f : LowIndex M rk (d+s) (d+t+1) a u m)
    (slot : OldSlot M (d+s) (d+t+1) i k a u z E) (le : z ≤ m)
    (sharp : Sharp M rk (rk true (j+s))) :
    ∃ l, LowCut M p n rk (d+s) (d+t+1) a (r+1) u m l := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := f.inside
  have := v.len
  have hl : d+t+1 < M.length := by omega
  have br : HighBranch M (d+s) (d+t+1-1) := rise.branch H.std hz
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have abs := (path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.2
  rw [eq] at abs
  have ch := f.left
  have mid := (br.high _ ch (by omega)).1
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have full := read_prefix H.std hv (by omega : d+s+m < d+t+1) (mem_children ch).1 hl.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))
  have tr := path.transfer H.std hv g ctx.within (eq.trans full)

  obtain ⟨mid',top'⟩ := v.target.high _ f.right (by omega)
  have rank := f.small.trans_le path.rank
  have atB : BumpAt M p n rk (a+m) := ⟨by omega,top',f.small.trans hr,
    fun nn h' => ctx.prior nn (h'.trans rank),fun g' call q le' sm =>
      ctx.lower g' call q le' (sm.trans rank)⟩

  have matched := f.matched H hv ht h hh ctx rise eq last v hz gap
  have maps (q) (pos : 1 < q) (len : q ≤ u) :
      BranchStep M (d+s) a q ((valuation (M.take (d+t+1))).v (d+s)) ((valuation M).v a) := by
    have first := first_child rise.child
    have hi := (br.high _ first (by omega)).1
    have short := high_read H.std hv (by omega : d+s+q ≤ M.length) pos first (by omega)
    rw [← full,← eq] at short
    rw [← eq]
    exact path.branchStep H.std hv h g rise ctx.small (r:=r+1) (fun _ h' => gap.same _ (by omega))
      (by have := gap.size;omega) pos short
  obtain ⟨_,q,qa,map⟩ := maps _ v.long le_rfl
  rw [show q = a-(d+s) by omega] at map
  have frame : LowFrame M p n rk (d+s) (d+t+1) a (r+1) u m :=
    ⟨matched,gap,v.finish.before,v.len,hl,br,v.target,tr,atB,map,abs⟩
  obtain ⟨l,wit⟩ := frame.witness H hv h hh hr
    (fun g' le' sm => sharp g' le' (sm.trans rank)) slot le
  have sync := wit.synced gap v.len hl maps
  refine ⟨l,frame,wit,wit.aligned gap,sync,fun active => ?_⟩
  have cut := wit.active frame.before gap active
  refine ⟨cut,fun route => ?_⟩
  have chain : Chain M (d+s+l) (a+l) (u-l) := ⟨cut,H.std,route,sync⟩
  have := wit.old
  have lt := sharp chain (by omega : 0 < u-l) (wit.sub.trans rank) wit.zero (by
    rw [show d+s+l+(u-l) = d+s+u by omega];exact active)
  rw [show d+s+l+(u-l) = d+s+u by omega] at lt
  exact wit.rev.not_gt (lt.trans_le (prior_le H.std hv (by omega) v.len hl))

def SegmentCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Stage M p n rk d j t s true → Sharp M rk (rk true (j+s)) →
  ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
  ∀ i k a L P w, LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w →
  ∀ r u, FinalReplay M (d+s) (j+s) (d+t+1) i a r u P →
    HeartGap M (d+s) a (r+1) u →
  ∀ m E, OldSlot M (d+s) (d+t+1) i k a u m E →
    (StableSlot M (d+s) (d+t+1) i k a u m ∨
      ∃ z l, m ≤ z ∧ LowCut M p n rk (d+s) (d+t+1) a (r+1) u z l) → False

theorem complete_of_segment_cases (remaining : SegmentCases) : Complete := by
  apply complete_of_old_branches
  intro M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot alt
  apply remaining M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot
  rcases alt with stable|⟨z,le,f⟩
  · exact .inl stable
  obtain ⟨l,cut⟩ := f.cut H hv ht h hh ctx rise eq last v hz gap slot le sharp
  exact .inr ⟨z,l,le,cut⟩


#print axioms LowIndex.cut
#print axioms complete_of_segment_cases
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
