import Inverse.VaultReturnGrandTie

/-! # Classify the step after the last high grandchild -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l : Nat}

theorem HighGrand.inside (hs : standard M) (g : HighGrand M x m l)
    (old : l < u) (len : x+u < M.length)
    (eq : CL (M.take (x+u)) (x+m) = D ++ [x+l])
    (path : Anc0 M (x+m) (x+l+1))
    (off : ¬ Anc0 M (x+l) (x+l+1)) : l+1 = u ∧ x+u ∈ children M (x+m) := by
  have := (mem_children g.leaf).1
  obtain ⟨j,hj,sub⟩ := child_toward path (by omega) (by omega)
  have same : j = x+l+1 := by
    apply sub.le.eq_or_lt.resolve_right
    intro lt
    have prev := anc_between sub (x+l) (by omega) (by omega)
    have h : j = x+l := by
      by_contra ne
      exact not_anc_sib hj g.leaf ne prev
    exact off (h ▸ sub)
  subst j
  have h : l+1 = u := by
    by_contra ne
    have mem := zero_take hj (zero_after hs g.top g.leaf g.zero hj (by omega)) (by omega : x+l+1 < x+u)
    have ord := cl_sorted (M.take (x+u)) (x+m)
    rw [eq] at mem ord
    have hm := (List.mem_append.mp mem).resolve_right (by simp)
    have := (List.pairwise_append.mp ord).2.2 _ hm _ List.mem_cons_self
    omega
  exact ⟨h,by rw [← h];exact hj⟩

structure GrandInner (M : Mat) (x b a u m l : Nat) : Prop where
  left : x+l+1 ∈ CL M (x+l)
  right : a+l+1 ∈ CL M (a+l)
  sub : (valuation (M.take b)).v (x+l) = (valuation (M.take b)).v (x+m)
  same : (valuation M).v (a+l) = (valuation (M.take b)).v (x+m)
  old : l < u

set_option maxHeartbeats 1000000 in
theorem CountedSpan.fork (H : Data M p) (hv : Prior M)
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
    GrandInner M (d+s) (d+t+1) a u m l ∨
      l+1 < u ∧ d+s+l+1 ∈ children M (d+s) := by
  have f := cnt.frame
  have y := cnt.tail
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have prev : Before M p rk (rk true a) := fun nn lt => ctx.prior nn (lt.trans_le path.rank)
  have zero := (ctx.window.same s ctx.within).2.2.trans rise.bottom
  have := f.inside
  have := f.len
  have := f.size
  have := gap.size
  obtain ⟨lc,rc,old,mem⟩ := y.grands H.std f high
  have := (mem_children lc.leaf).1
  have := (mem_children lc.child).1
  rcases lc.next (anc_between f.source.path _ (by omega) (by omega)) (by omega) with deep|child
  case inr =>
    right
    refine ⟨lt_of_le_of_ne (by omega) ?_,child⟩
    intro e
    exact not_anc_sib f.left child (by omega)
      (cnt.next_path H hv h hh hr v.finish.toFit last.heart.bottom high e.symm)
  left
  have jump := grand_jump H.std zero lc.child lc.mid lc.top lc.leaf lc.same lc.zero (by omega) deep
  have sub := left_jump H.std hv f.size (by omega) jump
  have upper := (grand_upper H hv ht h hh prev hr last.heart.bottom f.right rc.mid mem rc.same rc.zero).trans_eq
    cnt.stable.target
  have sm := (rank_at_child h mem).trans ((rank_at_child h f.right).trans hr)
  have st := Sibling.take (i:=d+t+1) H.std
  have cons := consistent st.1 st.2
  have good := (hv _ f.size).1.1
  have xl : d+s+l < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have left := o_cl_eq cons good xl
  have right := (output h hh (by omega : a+l < M.length) sm).1
  have lower := lev_le_of_le y.high
  rw [left,right,lev_psi,lev_psi,sub] at lower
  have same := upper.antisymm lower
  suffices on : Anc0 M (a+l) (a+l+1) by
    have local' : Anc0 M (d+s+l) (d+s+l+1) := by
      rcases (show l+1 ≤ u by omega).eq_or_lt with e|lt
      · subst u;exact high_ancestor gap old on
      exact (gap.same.ancestor lt.le (by omega : l ≤ l+1) (gap.same.depth lt)).mpr on
    exact ⟨child_of_grand H.std lc.zero local' (by omega),
      child_of_grand H.std rc.zero on (by omega),sub,same,old⟩
  by_contra off
  have bare : (valuation M).o (a+l) = Om ((valuation (M.take (d+t+1))).v (d+s+l)) := by
    rw [right,same,sub,children_nil_next off];rfl
  have tie := y.high.antisymm (by rw [bare,left];exact psi_le_psi_arg (z_le _))
  have out : ¬ Anc0 M (d+s+l) (d+s+l+1) := by
    intro on
    have mem' := child_of_grand st (by rw [entry_take M 2 (by omega),lc.zero] : entry (M.take (d+t+1)) 2 (d+s+l) = 0)
      (anc0_to_take on (by omega)) (by rw [List.length_take];omega)
    have floor := counted_floor cons good mem'
    rw [bare,left] at tie
    exact (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(z_lt_psi _ _ _).trans_le floor⟩) :
      Om ((valuation (M.take (d+t+1))).v (d+s+l)) < _).ne tie.symm
  obtain ⟨A,ea,_⟩ := y.old
  exact cnt.no_tie H hv ht h hh ctx rise eq last v hz gap slot
    (lc.inside H.std old (by omega) ea deep out).2 tie


#print axioms CountedSpan.fork
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
