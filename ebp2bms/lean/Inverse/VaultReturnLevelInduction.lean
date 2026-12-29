import Inverse.VaultReturnLevelBack

/-! # Descent to a low segment, the cut, or a forward upgrade -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

theorem HeartMatch.child_inside (hs : standard M) (same : HeartMatch M x i r u)
    (il : i+u ≤ M.length) (old : l < u) (child : x+l ∈ children M (x+m)) :
    i+l ∈ children M (i+m) := by
  have := (mem_children child).1
  have path := (same.ancestor old.le (by omega : m ≤ l) (same.depth old)).mp (anc0_of_child child)
  obtain ⟨j,hj,sub⟩ := child_toward path (by omega) (by omega)
  have X := (sInvXJ_std hs.1 hs.2).1
  have := same.depth (by omega : m < u)
  have := same.depth old
  have := X.r0p _ _ (mem_children_iff.mp child).2
  have := X.r0p _ _ (mem_children_iff.mp hj).2
  obtain rfl : j = i+l := by by_contra ne;have := anc0_e0_lt sub ne;omega
  exact hj

set_option maxHeartbeats 1400000 in
theorem LevelTrack.close (H : Data M p) (hv : Prior M)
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
    (left : Level M (d+s+z'))
    (upper : (valuation M).v (a+z') ≤ (valuation (M.take (d+t+1))).v (d+s+m))
    (sm : rk true (i+z') < rk true i) : LevelEnd M rk (d+s) (d+t+1) i a u m z' := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have := slot.pos
  have zero := (ctx.window.same s ctx.within).2.2.trans rise.bottom
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  suffices ∀ N z', u ≤ N+z' → LevelTrack M rk (d+s) (d+t+1) a u m z' →
      Level M (d+s+z') →
      (valuation M).v (a+z') ≤ (valuation (M.take (d+t+1))).v (d+s+m) →
      rk true (i+z') < rk true i → LevelEnd M rk (d+s) (d+t+1) i a u m z' by
    exact this u z' (by omega) pt left upper sm
  intro N
  induction N with
  | zero => intro j' len t';have := t'.old;omega
  | succ N ih =>
    intro q len cur lev bound sub
    have := cur.old
    have := cur.path.le
    rcases (show q+1 ≤ u by omega).eq_or_lt with e|lt
    · exact cur.end_here H hv ht h hh ctx rise eq last v gap slot cnt lev bound e.symm
    by_cases deep : Anc0 M (d+s+m) (d+s+q+1)
    case neg => exact cur.end_exit H hv ht h hh ctx rise eq last v hz gap slot cnt sharp sub lt deep
    have on := cur.inside gap lt deep
    obtain ⟨right,_⟩ := cur.copy_level H.std gap.same (by omega) gap.size.le (cl_mem_children f.right) lt on lev
    obtain ⟨eq',same⟩ := cur.equal_sub H hv h hh hr zero f deep bound
    have seen := child_of_grand (Sibling.take (i:=d+s+u) H.std)
      (by rw [entry_take M 2 (by omega),cur.zero] : entry (M.take (d+s+u)) 2 (d+s+q) = 0)
      (anc0_to_take on (by omega)) (by rw [List.length_take];omega)
    have lf := level_frame H hv ht h hh (cur.smaller.trans hr) f (by omega) cur.old lev right
      (List.ne_nil_of_mem seen) same cur.low cur.high
    obtain ⟨w',D',F',tail⟩ := lf.tail H hv h hr (cur.smaller.trans hr) hh
    have step := cnt.continue_at H hv ht h hh ctx rise eq last v gap slot cur.toLevelPoint lf tail cur.change
    apply cur.end_parent H hv ht h hh ctx rise eq last v gap slot cnt lf tail eq' same lt on
    obtain ⟨A,ea,_,_,ef⟩ := tail.old
    obtain ⟨lc,ll,lz⟩ := lev.old H.std (show d+s+w' ∈ CL (M.take (d+s+u)) (d+s+q) by simp [ea])
    rcases tail.advance H h f slot cur lf step with low|⟨later,next,lev',_⟩
    · exact low.end_at H hv ht h hh ctx rise eq last v hz gap slot cnt sharp (cur.path.trans (anc0_of_child lc))
    have mem : a+w' ∈ CL M (a+q) := by simp [ef]
    have rank := cur.smaller.trans_le path.rank
    have prev : Before M p rk (rk true (a+q)) := fun nn gt => ctx.prior nn (gt.trans rank)
    have small := (h.rank _ (mem_children (cl_mem_children mem)).2).1.trans (rank_at_child h mem)
    have le := right.sub H h hh prev (cl_mem_children mem) small (cur.smaller.trans hr)
    have ch := v.start.child_inside H.std (by omega) next.old lc
    have bot : entry M 2 (i+w') = 0 := (e2_of_col (v.start _ next.old)).trans lz
    have hit : i+w' ∈ CL M (i+q) := List.mem_filter.mpr ⟨ch,decide_eq_true (counted_zero bot)⟩
    exact ih w' (by omega) next lev' (le.trans bound) ((rank_at_child h hit).trans sub)


#print axioms LevelTrack.close
#print axioms HeartMatch.child_inside
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
