import Inverse.VaultReturnLevelRow

/-! # Close an unshifted segment at arbitrary depth and carry its estimate back -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

structure LevelEnd (M : Mat) (rk : Bool → Nat → Nat) (x b i a u m l : Nat) : Prop where
  off : ¬ Anc0 M (x+l) (x+u)
  tie : (valuation (M.take b)).o (x+l) = (valuation M).o (a+l)
  finish : ¬ Anc0 M (x+m) (x+u) →
    (valuation M).o (i+m) ≠ (valuation M).o (a+m) ∧
    (rk true (i+l) < rk true i → (valuation (M.take b)).o (x+l) ≤ (valuation M).o (i+l))

theorem branch_boundary (ch : x+m ∈ children M x) (path : Anc0 M (x+m) (x+l))
    (on : Anc0 M x (x+l+1)) (hl : x+l+1 < M.length)
    (off : ¬ Anc0 M (x+m) (x+l+1)) : x+l+1 ∈ children M x := by
  have := (mem_children ch).1
  have := path.le
  obtain ⟨j,hj,sub⟩ := child_toward on (by omega) hl
  rcases sub.le.eq_or_lt with rfl|lt
  · exact hj
  have e := anc_between sub (x+l) (by omega) (by omega)
  have same : j = x+m := by
    by_contra ne
    rcases anc0_total e path with h|h
    · exact not_anc_sib hj ch ne h
    exact not_anc_sib ch hj (Ne.symm ne) h
  exact (off (same ▸ sub)).elim

theorem LowSpan.end_at (H : Data M p) (hv : Prior M)
    (_ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (low : LowSpan M rk (d+s) (d+t+1) a u z')
    (path : Anc0 M (d+s+m) (d+s+z')) :
    LevelEnd M rk (d+s) (d+t+1) i a u m z' := by
  have closed := low.closed H hv h ctx rise eq last v hz gap slot sharp
  have f := cnt.frame
  have ch := last.path.move last.toVisit
  have sm := ch.rank.trans_lt ctx.small
  have prev : Before M p rk (rk true a) := fun nn lt => ctx.prior nn (lt.trans_le ch.rank)
  have := low.old
  have := v.len
  have := f.size
  have on := anc_between f.source.path (d+s+u) (by omega) (by omega)
  have tie := (closed.equal H hv h hh gap f.before on v.len f.size sm.le prev).1
  refine ⟨closed.outside,tie,fun off => ?_⟩
  have leaf := path.trans (closed.paths gap (by omega : z' ≤ u-1) (by omega)).1
  have child : d+s+u ∈ children M (d+s) := by
    have e : d+s+(u-1)+1 = d+s+u := by omega
    exact e ▸ branch_boundary f.left leaf (by rw [e];exact on) (by omega) (by rw [e];exact off)
  exact ⟨(slot.direct_gain H hv h hh last v gap child f.size f.source sm prev).ne,
    fun sub => tie.trans_le (closed.source_le H hv h hh last v gap child
      (sub.trans (last.path.rank.trans_lt ctx.small)) sm prev)⟩

theorem LevelEnd.lift_row (H : Data M p) (hv : Prior M)
    (_ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)

    {A : List Nat}
    (end' : LevelEnd M rk (d+s) (d+t+1) i a u m w')
    (outside : ¬ Anc0 M (d+s+m) (d+s+u))
    (pos : 0 < z') (sub : rk true (i+z') < rk true i)
    (prior : ∀ e ∈ kids (M.take (i+u)) (i+z'), lev e ≤ (valuation (M.take (i+u))).v (i+z'))
    (top : i+w' ∈ CL M (i+z') → (valuation M).v (i+w') ≤ (valuation M).v (i+z'))
    (old : CL (M.take (d+s+u)) (d+s+z') = A ++ [d+s+w'])
    (left : CL (M.take (d+t+1)) (d+s+z') = A ++ [d+s+w'])
    (same : (valuation M).v (i+z') = (valuation (M.take (d+t+1))).v (d+s+z')) :
    (valuation (M.take (d+t+1))).o (d+s+z') ≤ (valuation M).o (i+z') := by
  have f := cnt.frame
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := v.len
  have := v.long
  have := slot.inside
  have := gap.size
  have := last.heart.before
  have := last.path.road.1.le
  have il : i+u < M.length := by omega
  have hr := last.path.rank.trans_lt ctx.small
  have hi : i < M.length := by omega
  have start := f.left
  have up := (f.source.high _ start (by omega)).1
  have root := high_read H.std hv (by omega : d+s+u ≤ M.length) v.long
    (first_child rise.child) (by have := (f.source.high _ (first_child rise.child) (by omega)).1;omega)
  rw [← (read_prefix H.std hv (by omega : d+s+m < d+t+1) (mem_children start).1 f.size.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp start).2 (by omega)))),← eq] at root
  obtain ⟨_,q,hq,map⟩ := Broad.Chase.branchStep H.std hv h g rise ctx.small last.path v.start il.le v.long root
  rw [show q = i-(d+s) by omega] at map
  have hy : j+s < M.length := by omega
  exact row_lower_bound H hv h hh (sub.trans hr) (by omega) il v.len f.size pos prior top old left
    map (h.sub _ hy ((h.rank _ hy).1.trans ctx.small)) (h.sub _ hi ((h.rank _ hi).1.trans hr))
    (last.path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.1 same
    (fun mem => (end'.finish outside).2 ((rank_at_child h mem).trans sub))


#print axioms LowSpan.end_at
#print axioms LevelEnd.lift_row
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
