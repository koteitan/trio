import Inverse.VaultReturnShortShift

/-! # The paired exits coincide and their indices are ordered -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {L B P : List T} {w : T} {l : Nat}

theorem ExitPair.equal (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hr : rk true i < rk true n)
    (last : LastRise M rk y B i k a L P w) (v : FinalReplay M x y b i a r u P)
    (f : MiddleSlot M x b i k a u m P w) (g : ExitPair M x b i a u m q l)
    (br : HighBranch M x (b-1)) (zero : entry M 2 x = 0) (bl : b < M.length)
    (ab : Absorbs ((valuation (M.take b)).v x) ((valuation M).v i))
    (ab' : Absorbs ((valuation (M.take b)).v x) ((valuation M).v a))
    (big : (valuation (M.take b)).v (x+q) ≤
      shf ((valuation M).v i) ((valuation M).v a) ((valuation (M.take (i+u))).v (i+q))) :
    q = l := by
  have hs := H.std
  by_contra ne
  have lt := g.order.lt_of_ne ne
  have last' : ¬ q+1 < u := fun h' => ne (g.same h')
  have := v.len
  have := v.finish.size
  have := last.heart.before
  have := g.inside
  have := g.late
  have il : i+u < M.length := by omega
  have sa := (h.rank _ last.size).1.trans (last.smaller.trans hr)
  have lt' := strict_guard h last.heart.guard last.heart.before.ne' sa
  have vu := h.sub _ last.size sa
  have ch := cl_mem_children f.counted
  have mid := (v.source.high _ ch (by omega)).1
  have root := read_prefix hs hv (by omega : i+m < i+u) (mem_children ch).1 il.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact par1_of_child (mem_children_iff.mp ch).2 (by omega)))
  have left := g.left.child
  rw [children_take,List.mem_filter] at left
  have path := g.left.span.2.2.1
  obtain ⟨par,bot⟩ := g.left_par hs v bl.le il.le
  have ap := anc_between path (x+q) (by omega) (by omega)
  have dep := anc0_e0_lt (anc_between path (x+q+1) (by omega) (by omega)) (by omega)
  have X := (sInvXJ_std hs.1 hs.2).1
  have p := (mem_children_iff.mp left.1).2
  have := X.r0p _ _ p
  obtain ⟨mid,top⟩ := br.high _ left.1 (by omega)
  have := par1_entry_lt par
  have := (par1_facts par).2.2.2 _ (anc0_of_child left.1) ap (mem_children left.1).1.ne' (by omega)
  have jump := upg_of_anc_target (by omega : x+q+1 < M.length) (by omega) bot par
    (par1_of_child p (by omega)) (by
      rw [col_eq_entries,X.r0p _ _ p,zero,top,show entry M 1 (x+m) = entry M 1 (x+q) by omega])
    ap (by omega) (by omega)

  rw [left_jump hs hv bl (by omega : x+q+1 < b) jump] at big
  have gap := br.level hs hv bl lt'.le ab ab' left.1 (by omega) (f.above.trans_eq f.level.symm)
  have more := gap.next (Sibling.take hs) (hv _ il).1.1 g.right root vu lt' big
  rw [List.length_take] at more
  omega

theorem ExitPair.ordered (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1) (f : MiddleSlot M (d+s) (d+t+1) i k a u m P w)
    (pair : ExitPair M (d+s) (d+t+1) i a u m q l) :
    q = l ∧ (valuation (M.take (d+t+1))).v (d+s+q) ≤ (valuation M).v (i+q) := by
  have upper := pair.upper H hv h hh ctx rise eq last v hz f
  obtain ⟨_,le,ab⟩ := last.path.absorbs H h hh ctx.prior ctx.small rise.bottom
  have ab' := ((last.path.move last.toVisit).absorbs H h hh ctx.prior ctx.small rise.bottom).2.2
  rw [eq] at le ab ab'
  have := ctx.window.size
  have := ctx.window.before
  have zero := (ctx.window.same s ctx.within).2.2.trans rise.bottom
  have br := rise.branch H.std hz
  have sm := last.path.rank.trans_lt ctx.small
  refine ⟨pair.equal H hv h sm last v f br zero (by omega) ab ab' upper,le_of_not_gt ?_⟩
  intro low
  exact pair.no_cross H hv ht h hh (fun nn h' => ctx.prior nn (h'.trans_le last.path.rank))
    sm last v f br zero (by omega) le ab ab' ⟨low,upper⟩


#print axioms ExitPair.ordered
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
