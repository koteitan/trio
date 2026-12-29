import Inverse.VaultReturnSlotSplit

/-! # A strict loss forces the full source exit below the target -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem CountedSpan.exit_strict (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (pt : ExitPoint M (d+s) (d+s+m) (d+s+q)) (old : q < u)
    (small : (valuation M).o (i+m) < (valuation (M.take (d+t+1))).o (d+s+m))
    (child : d+s+q+1 ∈ children M (d+s)) (up : upg M (d+s+q) = some (d+s+q+1)) :
    (valuation M).v (i+q) < (valuation (M.take (d+t+1))).v (d+s+q) := by
  have f := cnt.frame
  have st := cnt.stable
  have g := ctx.window
  have := v.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have := pt.path.le
  have := (mem_children pt.child).1
  have il : i+u < M.length := by omega
  have hr := last.path.rank.trans_lt ctx.small
  have sm := (last.path.move last.toVisit).rank.trans_lt ctx.small
  have zero := (g.same s ctx.within).2.2.trans rise.bottom
  have cut := pt.take (by omega : d+s+q < d+t+1)
  have ex : BranchExit (M.take (d+t+1)) (d+s) (d+s+m) (d+s+q) := by
    refine ⟨cut.child,cut.path,cut.par,cut.bot,by rw [List.length_take];omega,.inr ⟨?_,?_⟩⟩
    · rw [children_take,List.mem_filter];exact ⟨child,decide_eq_true (by omega)⟩
    rwa [upg_take M (by omega)]
  by_contra! low
  apply small.not_ge
  have ch := f.left
  have mid := (f.source.high _ ch (by omega)).1
  have hp := par1_of_child (mem_children_iff.mp ch).2 (by omega)
  have root := read_prefix H.std hv (by omega : d+s+m < d+s+(q+1)) (mem_children ch).1 (by omega) (.inl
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
  apply exit_compare H hv h hh ex f.size f.source zero link v.start (by omega) v.len il
    (h.sub _ (by omega) ((h.rank _ (by omega)).1.trans hr)) abs.2.1 abs.2.2
    (gt.trans st.above) _ low ((rank_at_child h slot.first).trans hr)
  · rw [ea];simp [st.left]

theorem CountedSpan.source_floor (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true)
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (pt : ExitPoint M (d+s) (d+s+m) (d+s+q)) (old : q < u) :
    (valuation M).v a ≤ (valuation M).v (i+q) := by
  have f := cnt.frame
  have st := cnt.stable
  have := gap.size
  have := last.heart.before
  have il : i+u < M.length := by omega
  have hr := last.path.rank.trans_lt ctx.small
  have := f.len
  have := f.size
  have := f.inside
  have other := pt.copy H.std v.start old (by omega) il.le
  obtain ⟨mid,top⟩ := v.source.high _ other.child (by omega)
  apply last.toVisit.exit_floor H hv ht h hh (fun nn lt => ctx.prior nn (lt.trans_le last.path.rank)) hr
    other mid top (by omega) (other.rank H.std hv h.rank (by omega) slot.first) st.before
  rw [st.source]
  exact st.above


#print axioms CountedSpan.exit_strict
#print axioms CountedSpan.source_floor
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
