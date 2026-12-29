import Inverse.VaultReturnLayerCall

/-! # An output increase forces a later active node -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {A D F : List Nat} {l z' e : Nat}
namespace Layered

variable {D' F' : List Nat}

theorem output_row (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (cur : ActivePath.AllRaised M rk x b i a u m l z') (pt : RisingCall M rk x b a u n z' q)
    (out : RisingOutput M rk x b a u n z' q) :
    ∃ e A D F, q < e ∧ e < u ∧ MatchedRow M x b a u q e A D F := by
  obtain ⟨A,c,ea⟩ := (nil_or_snoc _).resolve_left out.old
  obtain ⟨lt,le⟩ := mem_children (cl_mem_children (show c ∈ CL (M.take (x+u)) (x+q) by simp [ea]))
  rw [List.length_take] at le
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ c)
  obtain ⟨D,F,row⟩ := BranchBounds.row hs hv f bound (cur.path.trans (anc0_of_child pt.child)) ea
  exact ⟨e,A,D,F,by omega,by omega,row⟩


set_option maxHeartbeats 1250000 in
theorem Core.output_active (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (pt : RisingCall M rk x b a u n z' q)
    (out : RisingOutput M rk x b a u n z' q)
    {A : List Nat} (row : MatchedRow M x b a u q e A D' F') :
    Anc0 M (x+e) (x+u) := by
  by_contra off
  have f := c.frame
  have := pt.old
  have := f.len
  have := f.size
  have := f.gap.room
  have := (mem_children pt.child).1
  have leaf := ActivePath.RisingCall.off_leaf H.std cur pt row off (by omega)
  have bound := c.bound
  have hr := c.small
  have oc := cl_mem_children (show x+e ∈ CL (M.take (x+u)) (x+q) by simp [row.old])
  obtain ⟨low,lim⟩ := mem_children oc
  rw [List.length_take] at lim
  have mem : a+e ∈ CL M (a+q) := by simp [row.right]
  obtain ⟨sub,_,nb⟩ := row.child (cur.path.trans (anc0_of_child pt.child))
  have start : PastNode M x u m e := ⟨sub,by omega,off,nb⟩
  have sm := (rank_at_child h mem).trans ((rank_at_child h out.seen).trans cur.smaller)
  obtain ⟨hi,top⟩ := cur.all _ pt.child (by omega)
  obtain ⟨cp,mid',top'⟩ := peer H.std f pt cur
  have diff := (head_le (row.cancel out.lose)).lt_of_ne (by
    intro eq
    have bot := (Layered.leaf H.std pt.old top (by omega) pt.path row off).2
    obtain ⟨j,ch,hj,late,bd⟩ := edge H.std hv f pt.old top' row out.lose leaf bot eq
    obtain ⟨g,gd,_,lo,gt⟩ := c.grand_guard H.std hv cur.toZeroNode pt.child pt.old top leaf bot ch
    have rank := (rank_at_child h out.seen).trans cur.smaller
    apply edge_loss H hv h hh (fun nn lt => c.prior nn (lt.trans rank)) out.gain.small
      f.size f.len ch hj late bd
    have := guard_mid_le gd
    exact ⟨g,le1_par1_up gd (par1_of_child (mem_children_iff.mp cp).2 (by omega))
      (mem_children cp).2,by omega,lo,gt⟩)
  obtain ⟨w',past,bot,lt,rank,end'⟩ := PastNode.seek H hv h hh f bound start hr le_rfl (by
    intro k le old _
    exact direct_closed leaf (by omega) (by omega)) (mode:=true) diff sm
  have := past.old
  have := past.path.le
  have end' := end'.resolve_right (fun neg => neg (anc_between c.active _ (by omega) (by omega)))
  apply c.terminal H hv ht h hh past bot lt rank end'
  intro w p' jump hp
  rcases (leaf_parent H.std f.gap pt.old cp top leaf end' jump hp).lt_or_eq with le|rfl
  · exact cur.block jump hp bot lt end' le
  have old := past.old
  have left := anc_between pt.path (x+w') (by omega) (by omega)
  have right := (f.gap.anc old (by omega : q ≤ w')).mp left
  have ex : ExitPoint M (x+z') (x+q) (x+w') := ⟨pt.child,left,
    (f.gap.toLayer.parent_iff H.std old).mpr hp,bot⟩
  obtain ⟨mid,top⟩ := cur.all _ pt.child (by omega)
  have read := left_jump H.std hv f.size (by omega)
    (ex.jump H.std cur.left.here mid top (by omega) (by rw [end'] at pt;exact pt.path))
  obtain ⟨ch,mid',_⟩ := peer H.std f pt cur
  have zero := (f.gap.bot _ old).trans bot
  have other : ExitPoint M (a+z') (a+q) (a+w') := ⟨ch,right,hp,zero⟩
  have prev := cur.smaller
  have hi := other.upper H hv ht h hh (fun nn sm => c.prior nn (sm.trans prev))
    (prev.trans c.small) cur.right.here out.seen mid' (by omega)
    (bottom_rank H.std hv h.rank out.seen right (by omega) zero)
  exact ((show (valuation (M.take b)).v (x+w') < (valuation M).v (a+w') from lt).not_ge
    (hi.trans_eq (out.same.symm.trans read.symm))).elim




set_option maxHeartbeats 1250000 in
theorem Core.output_pair (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (pt : RisingCall M rk x b a u n z' q)
    (out : RisingOutput M rk x b a u n z' q)
    (stop : ∀ e, LowerChoice M x b x a u z' e → False) :
    ∃ e, LivePair M x b a u z' q e := by
  have f := c.frame
  have := pt.old
  have := f.len
  have := f.size
  have := f.gap.room
  have := (mem_children pt.child).1
  have bound := c.bound
  obtain ⟨e,A,D',F',qe,old,row⟩ := output_row H.std hv f bound cur pt out
  obtain ⟨mid,top⟩ := cur.all _ pt.child (by omega)
  obtain ⟨ch,_,bot⟩ := old_zero H.std top (show x+e ∈ CL (M.take (x+u)) (x+q) by simp [row.old])
  have active := c.output_active H hv ht h hh cur pt out row
  have rev := head_le (row.cancel out.lose)
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have same := (X.loc.2.1 _ _ top ch).eq_or_lt
  rcases same with same|low
  case inr =>
    have left : LowerLink M (x+z') (x+e) :=
      .previous pt.child (.single ch low.le) (by omega)
    apply (stop e _).elim
    refine ⟨by omega,old,left,
      (f.gap.toLayer.lower old (by omega : z' ≤ e)).mp left, left,
      bot,rev,.inl active,?_⟩
    intro _ j lo hi
    rw [show j=a+(j-a) by omega]
    exact (f.gap.anc (by omega : j-a < u) (by omega : e ≤ j-a)).mp (anc_between active _ (by omega) (by omega))
  have mem : a+e ∈ CL M (a+q) := by simp [row.right]
  obtain ⟨peer,mr,_⟩ := peer H.std f pt cur
  have gd := guard_child pt.child cur.left.guard (cur.left.high.trans (by omega))
  have ge := guard_child ch gd (by have := cur.left.high;omega)
  have eqe := f.gap.along 0 e old ge
  have eqq := f.gap.along 0 q pt.old gd
  simp only [Nat.add_zero] at eqe eqq
  have er := cl_mem_children mem
  have par := par1_same_of_eq (mem_children er).2 (mem_children_iff.mp er).2
    (by omega : entry M 1 (a+e) = entry M 1 (a+q))
    (par1_of_child (mem_children_iff.mp peer).2 (by omega))
  have jump := grand_jump H.std cur.left.here pt.child mid top ch same bot (by omega)
    ((anc0_of_child ch).trans (anc_between active _ (by omega) (by omega)))
  have eqL := left_jump H.std hv f.size (by omega) jump
  refine ⟨e,old,ch,bot,same,active,mem,par,eqL,?_,rev⟩
  have st := Sibling.take (i:=b) H.std
  have lower := lev_le_of_le rev
  rw [o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 (by rw [List.length_take];omega :
    x+e < (M.take b).length),(output h hh (by omega)
    ((rank_at_child h mem).trans out.gain.small)).1,lev_psi,lev_psi] at lower
  have rnk := cur.smaller
  have upper := grand_upper H hv ht h hh (fun nn sm => c.prior nn (sm.trans rnk)) (rnk.trans c.small)
    cur.right.here out.seen mr mem (by omega) ((f.gap.bot e old).trans bot)
  exact lower.antisymm (upper.trans_eq (out.same.symm.trans eqL.symm))




end Layered

#print axioms Layered.Core.output_pair
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
