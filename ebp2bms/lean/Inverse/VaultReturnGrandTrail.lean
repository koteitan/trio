import Inverse.VaultReturnGrandExit

/-! # Start the subscript induction at the sibling after a high grandchild -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l : Nat}

theorem HighGrand.copy (hs : standard M) (g : HighGrand M x m l)
    (same : HeartMatch M x i r u) (xl : x+u ≤ M.length) (il : i+u ≤ M.length)
    (old : l < u) (br : HighBranch M i (i+u-1)) : HighGrand M i m l := by
  have := (mem_children g.leaf).1
  have := (mem_children g.child).1
  have child := (same.child_iff hs xl il (by omega : m < u)).mp g.child
  obtain ⟨mid,top⟩ := br.high _ child (by omega)
  have path := (same.ancestor old.le (by omega : m ≤ l) (same.depth old)).mp (anc0_of_child g.leaf)
  have X := (sInvXJ_std hs.1 hs.2).1
  have leaf : i+l ∈ children M (i+m) := by
    obtain ⟨j,hj,sub⟩ := child_toward path (by omega) (by omega)
    have := same.depth (by omega : m < u)
    have := same.depth old
    have := X.r0p _ _ (mem_children_iff.mp g.leaf).2
    have := X.r0p _ _ (mem_children_iff.mp hj).2
    obtain rfl : j = i+l := by
      by_contra ne
      have := anc0_e0_lt sub ne;omega
    exact hj
  have gd := le1_par1_up (le1_self (by omega)) g.par (mem_children g.leaf).2
  have eq := same.middle old
  rw [if_pos gd,g.same,g.mid] at eq
  have := same.base (by omega) (by omega)
  exact ⟨child,mid,top,leaf,by omega,(e2_of_col (same _ old)).trans g.zero⟩

set_option maxHeartbeats 1300000 in
theorem index_trail_from (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (sharp : Broad.Sharp M rk (rk true (j+s)))
    (start : m ≤ l) (run : IndexSlot M rk (d+s) (d+t+1) a u l)
    (src : i+l ∈ children M i) (small : rk false (i+l) < rk true i) :
    ∃ z, l ≤ z ∧ BumpEnd M p n rk (d+s) (d+t+1) i a (r+1) u l z := by
  have g := ctx.window
  have := g.before
  have := g.size
  have := ctx.within
  have := slot.inside
  have := v.len
  have hl : d+t+1 < M.length := by omega
  have br := rise.branch H.std hz
  have zero := (g.same s ctx.within).2.2.trans rise.bottom
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have abs := (path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.2
  rw [eq] at abs
  have ch := slot.left_child
  have mid := (br.high _ ch (by omega)).1
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have root := read_prefix H.std hv (by omega : d+s+m < d+s+u) (mem_children ch).1 (by omega) (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))
  have full := read_prefix H.std hv (by omega : d+s+m < d+t+1) (mem_children ch).1 hl.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))
  rw [← full,← eq] at root
  have step := Broad.Chase.branchStep H.std hv h g rise ctx.small path gap.same gap.size.le v.long root

  have := gap.size
  have := last.heart.before
  have il : i+u < M.length := by omega
  have sm := last.path.rank.trans_lt ctx.small
  obtain ⟨r',t',replay,_⟩ := Broad.Chase.replay H.std hv h g rise ctx.small last.path
  have len := replay.toFit.maximal v.start il.le
  have ot := h.sub _ (by omega : i < M.length) ((h.rank _ (by omega)).1.trans sm)
  have base := (last.path.absorbs H h hh ctx.prior ctx.small rise.bottom).2.1
  rw [eq] at base
  suffices ∀ z q, u ≤ q+z → m ≤ q → IndexSlot M rk (d+s) (d+t+1) a u q →
      i+q ∈ children M i → rk false (i+q) < rk true i →
      ∃ e, q ≤ e ∧ BumpEnd M p n rk (d+s) (d+t+1) i a (r+1) u q e by

    exact this u l (by omega) start run src small
  intro z
  induction z with
  | zero => intro q l _ f;have := f.inside;omega
  | succ z ih =>
    intro q l mq f src small
    rcases f.shape H.std hv gap br v.target v.len hl step with low|⟨tr,lt⟩
    · obtain ⟨e,cut⟩ := Broad.LowIndex.cut H hv ht h hh ctx rise eq last v hz gap low slot mq sharp
      have frame := cut.frame
      have bal := balance_bumps H hv h hh ctx rise eq last v hz gap slot sharp frame mq
      have sh := frame.shallow H hv h hh slot mq hr
        (fun g' lt sm' => sharp g' lt ((sm'.trans f.small).trans_le path.rank)) bal
      exact ⟨q,le_rfl,.last ⟨f.equal H.std hv h hr br v.target v.len hl gap.size abs bal,
        balanced_source H hv h hh ctx rise eq last v hz gap slot sharp frame mq src (small.trans sm)⟩,
        frame,bal,sh,src,small⟩
    have next := f.advance H.std hv h hh hr v.finish.toFit gap br v.target zero last.heart.bottom
      v.len hl abs tr lt
    have := next.inside
    have left := gap.same.triple H.std (by omega) lt f.right
      (by have := (v.target.high _ f.right (by omega)).1;omega) tr
    have other := replay.toFit.forward_triple H.std (by omega : q+2 < t') f.left
      (by have := (br.high _ f.left (by omega)).1;omega) left
    obtain ⟨src',small',one⟩ := other.read_next H.std h hh v.source src last.heart.zero il sm small next.inside
    have two := (tr.read_next H.std h hh v.target f.right last.heart.bottom gap.size hr f.small next.inside).2.2
    obtain ⟨e,le,tail⟩ := ih (q+3) (by omega) (by omega) next src' small'
    have bound := tail.trail.bound.back H.std hv (by simpa using br) hl zero f.left left
      (by omega) base ot abs f.above one two
    exact ⟨e,by omega,.more bound left other tr tail.trail,tail.frame,tail.balance,tail.shape,tail.source,tail.small⟩







set_option maxHeartbeats 850000 in
theorem CountedSpan.exit_eq (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l [] [])
    (e : GrandExit M (d+s) (d+t+1) a u m l)
    (jump : (valuation M).v (i+l) = (valuation M).v (i+(l+1)))
    (bound : IndexBounds M (d+s) (d+t+1) i a (l+1)) :
    (valuation M).o (i+m) = (valuation M).o (a+m) := by
  have f := cnt.frame
  have st := cnt.stable
  have g := ctx.window
  have := e.old
  have := v.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have := slot.pos
  have := e.exit.path.le
  have il : i+u < M.length := by omega
  have hr := last.path.rank.trans_lt ctx.small
  have sm := (last.path.move last.toVisit).rank.trans_lt ctx.small
  have tie : (valuation (M.take (d+t+1))).o (d+s+l) = (valuation M).o (a+l) := by
    rw [e.value,e.other,e.left,e.right,bound.eq]
  rw [cnt.tail.closed_eq H hv h hh sm f st.target tie]
  refine (slot.sub.trans_eq slot.term).antisymm ?_
  have zero := (g.same s ctx.within).2.2.trans rise.bottom
  have ch := f.left
  have mid := (f.source.high _ ch (by omega)).1
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have root := read_prefix H.std hv (by omega : d+s+m < d+s+(l+1)) (mem_children ch).1 (by omega) (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))
  have full := read_prefix H.std hv (by omega : d+s+m < d+t+1) (mem_children ch).1 f.size.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))
  rw [← full,← eq] at root
  have link := Broad.Chase.branchStep H.std hv h g rise ctx.small last.path (r:=r)
    (fun _ h' => v.start _ (by omega)) (by omega) (by omega) root
  have abs := last.path.absorbs H h hh ctx.prior ctx.small rise.bottom
  rw [eq] at abs link
  have sa := (h.rank _ last.size).1.trans sm
  have gt := strict_guard h last.heart.guard last.heart.before.ne' sa
  have ne := cl_extend (Sibling.take (i:=d+t+1) H.std) (prior_part hv _)
    (by rw [List.length_take];omega : d+s+u ≤ (M.take (d+t+1)).length) (d+s+m)
  obtain ⟨A,ea⟩ := ne
  rw [List.take_take,min_eq_left v.len.le] at ea
  apply exit_compare H hv h hh e.exit f.size f.source zero link v.start (by omega) v.len il
    (h.sub _ (by omega) ((h.rank _ (by omega)).1.trans hr)) abs.2.1 abs.2.2
    (gt.trans st.above) _ _ ((rank_at_child h slot.first).trans hr)
  · rw [ea];simp [st.left]
  rw [e.left,jump];exact bound.le

#print axioms CountedSpan.exit_eq
#print axioms HighGrand.copy
#print axioms index_trail_from
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
