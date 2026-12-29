import Inverse.VaultReturnLayerLower

/-! # Recentering guards and bounding jumps at the first different child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {A D F : List Nat} {l z' e : Nat}
namespace Layered

theorem Core.path_guard (hs : standard M) (hv : Prior M)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z') :
    PathGuard M (x+z') b (a+z') (u-z') := by
  have f := c.frame
  have := f.len
  have := f.size
  have := f.inside
  have := f.gap.room
  have := (mem_children f.left).1
  have := cur.old
  unfold PathGuard
  rw [show x+z'+(u-z')=x+u by omega,show a+z'+(u-z')=a+u by omega]
  intro bot parent depth
  have := f.gap.depth _ cur.old
  have eq : entry M 0 (a+u) + entry M 0 x = entry M 0 (x+u) + entry M 0 a := by omega
  have X := (sInvXJ_std hs.1 hs.2).1
  by_cases hi : entry M 1 x+1 < entry M 1 (x+u)
  · obtain ⟨q,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (x+u))
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have lq := par_lt _ _ _ _ hp
    obtain ⟨j,gd,mid,same⟩ := cur.bridge.copy q (parent _ hp) (by omega)
    have := f.gap.drop eq z' cur.old cur.active
    have := cur.bridge.offset
    rw [read_prefix hs hv f.len lq f.size.le (.inl (by rw [par_take M 1 _ f.len,hp]))] at same
    exact ⟨j,gd,by omega,same.symm.trans_lt (strict_ancestor hs hv f.len f.size hp)⟩
  have below (q) (hp : par M 1 (x+u) = some q) : TRIO.le1 M q x := by
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have gd := parent _ hp
    have path := earlier_of_guard cur.left.guard (row_one gd) (by omega)
    exact (le1_window (by omega) path).mpr fun _ h h' ne =>
      (le1_window gd.2.1 (row_one gd)).mp gd _ h (h'.trans (row_one cur.left.guard)) ne
  obtain ⟨j,gd,mid,gt⟩ := c.guard bot below eq
  exact ⟨j,guard_comp gd cur.right.guard,mid,gt⟩

theorem direct_peer (hs : standard M) (gap : LayerGap M x a u) (old : l < u)
    (ch : x+u ∈ children M (x+l)) (path : Anc0 M (a+l) (a+u)) :
    a+u ∈ children M (a+l) := by
  have dr := gap.slice old
  have h := dr.direct_drop hs (by rw [show x+l+(u-l)=x+u by omega];exact ch)
    (by rw [show a+l+(u-l)=a+u by omega];exact path)
  rw [show a+l+(u-l)=a+u by omega] at h
  exact h.1

theorem direct_guard (hs : standard M) (br : ActivePath.ZeroBridge M x b a (x+l) (a+l))
    (gap : LayerGap M x a u) (old : l < u)
    (child : x+u ∈ children M (x+l))
    (path : Anc0 M (a+l) (a+q)) (end' : u = q+1)
    (jump : upg M (a+q) = some k) (hp : par M 1 (a+q) = some p) : p < a+l := by
  have := gap.room
  have := gap.depth _ old
  have X := (sInvXJ_std hs.1 hs.2).1
  have := X.r0p _ _ (mem_children_iff.mp child).2
  have := X.r1s _ _ (mem_children_iff.mp child).2
  have := X.z2 (x+u)
  have := gap.last
  apply ActivePath.earlier_parent path _ jump hp
  by_cases eq : k = a+q+1
  case neg =>
    have h := upg_climb_e0 jump eq
    rw [show a+q+1=a+u by omega] at h
    omega
  rw [show k=a+u by omega] at jump ⊢
  obtain ⟨t,he,hq,col',_⟩ := upg_spec jump
  rw [hp] at he
  obtain rfl := Option.some.inj he
  have dep := e0_of_col col'
  by_contra! bad
  have eq := anc0_eq_of_e0 (anc0_of_par _ _ _ _ hp) path (by omega)
  subst p
  have := par1_entry_lt hq
  have := e2_of_col col'
  have := br.right.here
  have := gap.drop (by omega) l old (anc0_of_child child)
  omega

end Layered


namespace Layered

theorem Core.direct_upper (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (child : x+u ∈ children M (x+z'))
    {mode : Bool} (pt : PastNode M x u m q) (gt : z' < q)
    (sm : rk mode (a+q) < rk true a) :
    ¬ PastStrict M x b a q mode := by
  intro bad
  have f := c.frame
  have := cur.old
  have := f.len
  have := f.size
  have bound := c.bound
  have hr := c.small
  obtain ⟨t',past,bot,lt,rank,end'⟩ := PastNode.seek H hv h hh f bound pt hr gt
    (fun _ le old _ => direct_closed child le old) bad sm
  have := past.path.le
  have := past.old
  have end' := end'.resolve_right (fun neg => neg (anc_between c.active _ (by omega) (by omega)))
  have sub := (f.gap.anc past.old (by omega : z' ≤ t')).mp
    (anc_between cur.active _ (by omega) (by omega))
  have := cur.old
  exact c.terminal H hv ht h hh past bot lt rank end'
    (fun _ _ jump hp => cur.block jump hp bot lt end' (direct_guard H.std cur.bridge f.gap cur.old child sub end' jump hp))

theorem zero_row (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z') (more : z'+1 < u) :
    ∃ q A D F, z' < q ∧ q < u ∧ MatchedRow M x b a u z' q A D F := by
  have := f.len
  have := f.size
  have seen := child_of_grand (Sibling.take (i:=x+u) hs)
    (by rw [entry_take M 2 (by omega),cur.left.here] : entry _ 2 (x+z') = 0)
    (anc0_to_take (anc_between cur.active _ (by omega) (by omega)) (by omega)) (by rw [List.length_take];omega)
  obtain ⟨A,e,ea⟩ := (nil_or_snoc _).resolve_left (List.ne_nil_of_mem seen)
  obtain ⟨lt,le⟩ := mem_children (cl_mem_children (show e ∈ CL (M.take (x+u)) (x+z') by simp [ea]))
  rw [List.length_take] at le
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ e)
  obtain ⟨D,F,row⟩ := BranchBounds.row hs hv f bound cur.path ea
  exact ⟨q,A,D,F,by omega,by omega,row⟩




theorem Core.fresh_le (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (lose : ¬ Outrun (kids (M.take b) (x+z')) (kids M (a+z')))
    (leaf : x+u ∈ children M (x+z'))
    (fresh : x+u ∈ CL (M.take (x+u+1)) (x+z')) :
    ∃ j', j' ∈ CL M (a+z') ∧ a+u ≤ j' ∧
      (valuation (M.take b)).o (x+u) ≤ (valuation M).o j' := by
  have f := c.frame
  have := f.len
  have := f.size
  have := f.gap.room
  have := cur.old
  obtain ⟨S,ed⟩ := short_cl H.std hv (by omega : x+u+1 ≤ b) f.size.le (x+z')
  rw [cl_snoc H.std hv leaf fresh] at ed
  by_cases more : z'+1 < u
  case neg =>
    have nil : CL (M.take (x+u)) (x+z') = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hk
      obtain ⟨lt,le⟩ := mem_children (cl_mem_children hk)
      rw [List.length_take] at le;omega
    rw [Divergence.kids,Divergence.kids,ed,nil,List.nil_append,List.singleton_append,List.map_cons] at lose
    cases e : CL M (a+z') with
    | nil => rw [e,List.map_nil] at lose;exact (lose (.inl ⟨_,_,rfl⟩)).elim
    | cons k R =>
      have mem : k ∈ CL M (a+z') := by simp [e]
      rw [e,List.map_cons] at lose
      exact ⟨k,List.mem_cons_self,by have := (mem_children (cl_mem_children mem)).1;omega,head_le lose⟩
  have bound := c.bound
  obtain ⟨q,A,D',F',up,old,row⟩ := zero_row H.std hv f bound cur more
  obtain ⟨sub,_,nb⟩ := row.child cur.path
  have pt : PastNode M x u m q := ⟨sub,old,direct_closed leaf up old,nb⟩
  have mem : a+q ∈ CL M (a+z') := by simp [row.right]
  have le : (valuation M).o (a+q) ≤ (valuation (M.take b)).o (x+q) :=
    le_of_not_gt (fun lt => c.direct_upper H hv ht h hh cur
      leaf pt up (mode:=true) ((rank_at_child h mem).trans cur.smaller) lt)
  have no := row.cancel lose
  have tie := le.antisymm (head_le no)
  rw [row.old,List.append_assoc,List.singleton_append,List.append_assoc,List.cons_append,
    List.nil_append,row.left] at ed
  have e := (List.cons.inj (List.append_cancel_left ed)).2
  rw [tie,e,List.map_cons] at no
  cases F' with
  | nil => exact (no (.inl ⟨_,_,rfl⟩)).elim
  | cons j' F' =>
    have mem : j' ∈ CL M (a+z') := by simp [row.right]
    have peer := direct_peer H.std f.gap cur.old leaf (by
      apply growing_list H.std hv (by omega) f.gap.room
      intro eq
      rw [row.right,row.peer] at eq
      have := congrArg List.length eq
      simp only [List.length_append,List.length_cons,List.length_nil] at this
      omega)
    refine ⟨j',mem,?_,head_le (fun win => no (win.cons _))⟩
    by_contra! lt
    have early := cl_earlier peer mem lt
    have ord := cl_sorted M (a+z')
    rw [row.peer] at early
    rw [row.right,← List.singleton_append (x:=a+q),← List.append_assoc] at ord
    exact lt_irrefl _ ((List.pairwise_append.mp ord).2.2 _ early _ List.mem_cons_self)


end Layered


namespace Layered
theorem direct_cap (H : Data M p) (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (br : ActivePath.ZeroBridge M x b a (x+s) (a+s)) (gap : LayerGap M x a u)
    (ch : x+u ∈ children M (x+s)) (prior : Before M p rk (rk true (a+s)))
    (sm : rk true (a+s) < rk true n) (mem : k ∈ CL M (a+s)) (late : a+u ≤ k)
    (peer : a+u ∈ children M (a+s)) :
    lev ((valuation M).o k) ≤ succ ((valuation M).v (a+s)) := by
  have old : s < u := by have := (mem_children ch).1;omega
  have bot : entry M 2 (a+u) = 0 := by
    by_cases low : entry M 1 (a+u) ≤ entry M 1 (a+s)
    · exact flat_zero H.std br.right.here low peer
    have X := (sInvXJ_std H.std.1 H.std.2).1
    have := X.r0p _ _ (mem_children_iff.mp peer).2
    have := X.r0p _ _ (mem_children_iff.mp ch).2
    have := X.r1s _ _ (mem_children_iff.mp ch).2
    have := X.z2 (x+u)
    have := gap.depth _ old
    have := gap.drop (by omega) s old (anc0_of_child ch)
    omega
  have zero : ZeroChild M (a+s) (a+u) := ⟨peer,br.right.here,bot⟩
  have child := cl_mem_children mem
  have next : ZeroChild M (a+s) k := ⟨child,br.right.here,zero.zero H.std child late⟩
  have kl := (mem_children child).2
  have rank := rank_at_child h mem
  have sub := (h.rank _ kl).1.trans rank
  rcases lt_trichotomy (entry M 1 k) (entry M 1 (a+s)) with lt|eq|gt
  · rw [(output h hh kl (rank.trans sm)).1,lev_psi]
    exact (child_below_parent H h hh prior child sub sm lt).le.trans (lt_succ_iff.mpr le_rfl).le
  · rw [(output h hh kl (rank.trans sm)).1,lev_psi]
    exact (same_level_bound H h hh prior br.right.here next.endZero eq child sub sm).trans
      (lt_succ_iff.mpr le_rfl).le
  exact (next.successor H h hh sm gt).le



theorem Core.direct (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (lose : ¬ Outrun (kids (M.take b) (x+z')) (kids M (a+z')))
    (leaf : x+u ∈ children M (x+z'))
    (fresh : x+u ∈ CL (M.take (x+u+1)) (x+z')) : False := by
  have f := c.frame
  have := f.len
  have := f.size
  have := f.gap.room
  have := cur.old
  have st := Sibling.take (i:=b) H.std
  have hl : x+u < (M.take b).length := by rw [List.length_take];omega
  have good := (hv _ f.size).1.1
  have level := o_cl_eq (consistent st.1 st.2) good hl
  obtain ⟨j',mem,late,ge'⟩ := c.fresh_le H hv ht h hh cur lose leaf fresh
  have rank := cur.smaller
  have sm := rank.trans c.small
  have prior : Before M p rk (rk true (a+z')) := fun nn lt => c.prior nn (lt.trans rank)
  have child := cl_mem_children mem
  have kl := (mem_children child).2
  have small := (h.rank _ kl).1.trans (rank_at_child h mem)
  have ch := direct_peer H.std f.gap cur.old leaf (anc_between (anc0_of_child child) _ (by omega) late)

  have ge := lev_le_of_le ge'
  by_cases bot : entry M 2 (x+u) = 0
  case neg =>
    obtain ⟨S,ed⟩ := short_cl H.std hv (by omega : x+u+1 ≤ b) f.size.le (x+z')
    have counted : x+u ∈ CL (M.take b) (x+z') := by
      rw [ed];exact List.mem_append_left _ fresh
    have up := lt_of_not_ge fun le => bot (flat_zero H.std cur.left.here le leaf)
    obtain ⟨W,ev,step⟩ := tall_counted st good counted
      (by rw [entry_take M 1 (by omega),entry_take M 1 f.len];exact up)
      (by rw [entry_take M 2 f.len];exact bot)
    have cap := direct_cap H h hh cur.bridge f.gap leaf prior sm mem late ch
    rw [ev,cur.bridge.same] at ge
    rw [← add_one_eq_succ (h.sub _ (by omega) ((h.rank _ (by omega)).1.trans sm))] at cap
    exact (ge.trans cap).not_gt (add_lt_add_left _ ((by decide : one < omega one).trans_le step))
  rw [level,(output h hh kl ((rank_at_child h mem).trans sm)).1,lev_psi,lev_psi] at ge
  apply ge.not_gt
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have := X.r1s _ _ (mem_children_iff.mp leaf).2
  have := f.gap.depth _ cur.old
  have := f.gap.drop (by omega) z' cur.old (anc0_of_child leaf)
  by_cases low : entry M 1 (x+u) ≤ entry M 1 (x+z')
  · have guard := c.path_guard H.std hv cur
    unfold PathGuard at guard
    rw [show x+z'+(u-z')=x+u by omega,show a+z'+(u-z')=a+u by omega] at guard
    obtain ⟨j,gd,mid,gt⟩ := guard bot (fun _ hp =>
      guard_below leaf (le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans (mem_children leaf).2))
        hp (mem_children leaf).2) (par_lt _ _ _ _ hp).ne) (by omega)
    have le := child_mid H.std ch child late
    exact (child_ceiling H h hh prior gd child small sm (by omega) (le.trans mid)).trans_lt gt
  have big := strict_ancestor H.std hv f.len f.size
    (par1_of_child (mem_children_iff.mp leaf).2 (lt_of_not_ge low))
  rw [← read_prefix H.std hv f.len (mem_children leaf).1 f.size.le (.inl
    (by rw [par_take M 1 _ f.len];exact par1_of_child (mem_children_iff.mp leaf).2 (lt_of_not_ge low))),
    cur.bridge.same] at big
  have le := (child_mid H.std ch child late).trans (by omega : entry M 1 (a+u) ≤ entry M 1 (a+z'))
  rcases le.lt_or_eq with lt|e
  · exact (child_below_parent H h hh prior child small sm lt).trans big
  exact (same_level_bound H h hh prior cur.right.here (flat_zero H.std cur.right.here e.le child)
    e child small sm).trans_lt big






end Layered

#print axioms Layered.Core.direct
#print axioms Layered.Core.fresh_le
#print axioms Layered.Core.path_guard
#print axioms Layered.direct_guard
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
