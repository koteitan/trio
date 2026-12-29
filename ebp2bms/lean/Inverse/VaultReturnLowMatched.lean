import Inverse.VaultReturnTripleOrigin

/-! # A reversal below a low bump has a shared unshifted grandchild -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure MatchedIndex (M : Mat) (rk : Bool → Nat → Nat) (x b a u m : Nat) : Prop
    extends LowIndex M rk x b a u m where
  leftFront : Front M (x+m)
  rightFront : Front M (a+m)
  within : m+2 < u
  middle : entry M 1 (x+m+2) = entry M 1 (a+m+2)
  ceiling : entry M 1 (x+m+2) ≤ entry M 1 x
  order : (valuation (M.take b)).o (x+m+2) ≤ (valuation M).o (a+m+2)

variable {L P : List T} {w : T}
set_option maxHeartbeats 1000000 in
theorem LowIndex.matched (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (hz : entry M 2 c = 1)
    (gap : HeartGap M (d+s) a (r+1) u)
    (f : LowIndex M rk (d+s) (d+t+1) a u m) :
    MatchedIndex M rk (d+s) (d+t+1) a u m := by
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
  have root := read_prefix H.std hv (by omega : d+s+m < d+s+u) (mem_children ch).1 (by omega) (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))
  have full := read_prefix H.std hv (by omega : d+s+m < d+t+1) (mem_children ch).1 hl.le (.inl
    (by rw [par_take M 1 _ (by omega)];exact hp))
  have tr := path.transfer H.std hv g ctx.within (eq.trans full)
  rw [← full,← eq] at root
  have step := path.branchStep H.std hv h g rise ctx.small gap.same gap.size.le v.long root
  obtain ⟨left,right,le,inc⟩ := f.weights H.std hv h hr br v.target v.len hl gap.size abs
  have fr := f.front H.std hv gap br v.len hl step inc
  obtain ⟨mid',top'⟩ := v.target.high _ f.right (by omega)
  have rank := f.small.trans_le path.rank
  have atB : BumpAt M p n rk (a+m) := ⟨by omega,top',f.small.trans hr,
    fun nn h' => ctx.prior nn (h'.trans rank),fun g' call q le' sm =>
      ctx.lower g' call q le' (sm.trans rank)⟩
  have both := f.pair H hv h hh atB tr br v.target gap v.len hl fr left right le
  have rr := both.right
  rcases both.alt with ⟨l,same,ord⟩|⟨e,triple,high⟩
  · refine ⟨f,fr,rr,l,same,?_,ord⟩
    by_contra! high
    have X := (sInvXJ_std H.std.1 H.std.2).1
    have := X.loc.2.1 _ _ (e2_of_col fr.bumpCol) fr.grand
    have := bump_e1 fr.bumpCol
    have triple : Triple M (d+s+m) := ⟨fr.first,fr.bumpCol,fr.grand,by omega⟩
    have right' := v.finish.toFit.forward_triple H.std l ch (by omega) triple
    exact f.low ⟨_,_,right'.bumpChild,right'.shape,right'.grand,right'.mid.ge⟩
  subst u
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have dep : entry M 0 (a+(m+2)) = entry M 0 a + 3 := by
    rw [← Nat.add_assoc,X.r0p _ _ (mem_children_iff.mp rr.grand).2,
      X.r0p _ _ (mem_children_iff.mp rr.first).2,X.r0p _ _ (mem_children_iff.mp f.right).2]
  obtain ⟨b,gd,em,ev⟩ := path.triple_bound H hv ht h hh ctx rise hz eq v.finish.toFit
    gap.size ch triple dep high
  obtain ⟨j',k',hc,hk,ge,_⟩ := f.leading H hv h hh atB tr br v.target v.len hl fr left right le
  have kl := (mem_children hk).2
  have sm := atB.rank h hc hk
  have rank' := (h.rank _ kl).1.trans sm
  have gr := le1_par1_up gd (par1_of_child (mem_children_iff.mp f.right).2 (by omega))
    (mem_children f.right).2
  have low : entry M 1 k' < entry M 1 (a+m) :=
    lt_of_not_ge fun h' => f.low ⟨_,_,hc.1,hc.2,hk,h'⟩
  have limit : (valuation M).v k' ≤ (valuation M).v b := by
    apply ceiling H h hh atB.prior ((guard_rank h.rank gr).trans_lt atB.small)
      ((middle_ancestor gr).trans (anc0_of_child hc.1)) hc.2 hk rank' atB.small low
      ((front_of H.std hc.1 hc.2 hk).2.trans em)
    intro w path ne le
    have := bump_e1 hc.2
    have sub := anc0_par (anc0_par path ne (mem_children_iff.mp hk).2)
      (by intro e;subst w;omega) (mem_children_iff.mp hc.1).2
    exact earlier_of_guard gr sub (by have := (front_of H.std hc.1 hc.2 hk).2;omega)
  have st := Sibling.take (i:=d+t+1) H.std
  have comp := lev_le_of_le ge
  rw [(output h hh kl (sm.trans atB.small)).1,o_cl_eq (consistent st.1 st.2) (hv _ hl).1.1
    (by rw [List.length_take];omega : d+s+m+2 < (M.take (d+t+1)).length),lev_psi,lev_psi] at comp
  exact (ev.not_ge (comp.trans limit)).elim


#print axioms LowIndex.matched
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
