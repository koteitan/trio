import Inverse.VaultReturnLiveLower

/-! # Compare the first fresh summand even when the previous row is empty -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {e : Nat}
namespace ActivePath

theorem ZeroNode.block (cur : ZeroNode M rk x b i a u m l z')
    (jump : upg M (a+q) = some k) (hp : par M 1 (a+q) = some p)
    (bot : entry M 2 (x+q) = 0) (diff : PastStrict M x b a q false)
    (end' : u = q+1) (low : p < a+z') : p ≤ a := by
  have := cur.old
  have path := cur.active
  rw [end'] at path
  exact (cur.protectedPath q (by omega) (by omega) path bot _ _ jump hp low).resolve_right
    (fun le => le.not_gt diff)

theorem ZeroNode.direct_upper (H : Data M p) (hv : Prior M)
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
    (on : Anc0 M (d+s+m) (d+s+u))
    (cur : ZeroNode M rk (d+s) (d+t+1) i a u m l z')
    (child : d+s+u ∈ children M (d+s+z'))
    {mode : Bool} (pt : PastNode M (d+s) u m q) (gt : z' < q)
    (sm : rk mode (a+q) < rk true a) :
    ¬ PastStrict M (d+s) (d+t+1) a q mode := by
  intro bad
  have f := cnt.frame
  have := cur.old
  have := f.len
  have := f.size
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  have hr := (last.path.move last.toVisit).rank.trans_lt ctx.small
  obtain ⟨t',past,bot,lt,rank,end'⟩ := pt.seek H hv h hh f bound hr gt
    (fun _ le old _ => direct_closed child le old) bad sm
  have := past.path.le
  have := past.old
  have end' := end'.resolve_right (fun neg => neg (anc_between on _ (by omega) (by omega)))
  have sub := (gap.same.ancestor past.old.le (by omega : z' ≤ t') (gap.same.depth past.old)).mp
    (anc_between cur.active _ (by omega) (by omega))
  have := cur.old
  exact past.terminal H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on bot lt rank end'
    (fun _ _ jump hp => cur.block jump hp bot lt end' (cur.bridge.direct_guard H.std gap cur.old (by omega) child sub end' jump hp))

theorem ZeroNode.row (hs : standard M) (hv : Prior M)
    (f : StableFrame M x b a r u m) (bound : BranchBounds M x b a u m)
    (cur : ZeroNode M rk x b i a u m l z') (more : z'+1 < u) :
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
  obtain ⟨D,F,row⟩ := bound.row hs hv f cur.path ea
  exact ⟨q,A,D,F,by omega,by omega,row⟩



theorem ZeroNode.fresh_le (H : Data M p) (hv : Prior M)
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
    (cur : ZeroNode M rk (d+s) (d+t+1) i a u m l z')
    (lose : ¬ Outrun (kids (M.take (d+t+1)) (d+s+z')) (kids M (a+z')))
    (leaf : d+s+u ∈ children M (d+s+z'))
    (fresh : d+s+u ∈ CL (M.take (d+s+u+1)) (d+s+z')) :
    ∃ j', j' ∈ CL M (a+z') ∧ a+u ≤ j' ∧
      (valuation (M.take (d+t+1))).o (d+s+u) ≤ (valuation M).o j' := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := cur.old
  obtain ⟨S,ed⟩ := short_cl H.std hv (by omega : d+s+u+1 ≤ d+t+1) f.size.le (d+s+z')
  rw [cl_snoc H.std hv leaf fresh] at ed
  by_cases more : z'+1 < u
  case neg =>
    have nil : CL (M.take (d+s+u)) (d+s+z') = [] := by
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
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  obtain ⟨q,A,D',F',up,old,row⟩ := cur.row H.std hv f bound more
  obtain ⟨sub,_,nb⟩ := row.child cur.path
  have pt : PastNode M (d+s) u m q := ⟨sub,old,direct_closed leaf up old,nb⟩
  have mem : a+q ∈ CL M (a+z') := by simp [row.right]
  have on := cur.path.trans cur.active
  have le : (valuation M).o (a+q) ≤ (valuation (M.take (d+t+1))).o (d+s+q) :=
    le_of_not_gt (fun lt => cur.direct_upper H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on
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
    have peer := direct_peer H.std gap cur.old leaf (by
      apply growing_list H.std hv (by omega) gap.size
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

end ActivePath


namespace ActivePath


theorem direct_cap (H : Data M p) (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (br : ZeroBridge M x b a (x+s) (a+s)) (gap : HeartGap M x a r u)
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
    have := gap.same.depth old
    have := br.offset
    have := (mem_children ch).2
    have := gap.same.base gap.pos (by omega)
    have dr := gap.drop
    rw [entry_col M (a+u),heartCol] at dr
    simp only [TRIO.collt] at dr
    split at dr <;> omega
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


set_option maxHeartbeats 900000 in
theorem ZeroNode.direct (H : Data M p) (hv : Prior M)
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
    (cur : ZeroNode M rk (d+s) (d+t+1) i a u m l z')
    (lose : ¬ Outrun (kids (M.take (d+t+1)) (d+s+z')) (kids M (a+z')))
    (leaf : d+s+u ∈ children M (d+s+z'))
    (fresh : d+s+u ∈ CL (M.take (d+s+u+1)) (d+s+z')) : False := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := cur.old
  have st := Sibling.take (i:=d+t+1) H.std
  have hl : d+s+u < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have good := (hv _ f.size).1.1
  have level := o_cl_eq (consistent st.1 st.2) good hl
  obtain ⟨j',mem,late,ge'⟩ := cur.fresh_le H hv ht h hh ctx rise eq last v hz gap slot cnt sharp lose leaf fresh
  have path := last.path.move last.toVisit
  have rank := cur.smaller.trans_le path.rank
  have sm := rank.trans ctx.small
  have prior : Before M p rk (rk true (a+z')) := fun nn lt => ctx.prior nn (lt.trans rank)
  have child := cl_mem_children mem
  have kl := (mem_children child).2
  have small := (h.rank _ kl).1.trans (rank_at_child h mem)
  have ch := direct_peer H.std gap cur.old leaf (anc_between (anc0_of_child child) _ (by omega) late)

  have ge := lev_le_of_le ge'
  by_cases bot : entry M 2 (d+s+u) = 0
  case neg =>
    obtain ⟨S,ed⟩ := short_cl H.std hv (by omega : d+s+u+1 ≤ d+t+1) f.size.le (d+s+z')
    have counted : d+s+u ∈ CL (M.take (d+t+1)) (d+s+z') := by
      rw [ed];exact List.mem_append_left _ fresh
    have up := lt_of_not_ge fun le => bot (flat_zero H.std cur.left.here le leaf)
    obtain ⟨W,ev,step⟩ := tall_counted st good counted
      (by rw [entry_take M 1 (by omega),entry_take M 1 f.len];exact up)
      (by rw [entry_take M 2 f.len];exact bot)
    have cap := direct_cap H h hh cur.bridge gap leaf prior sm mem late ch
    rw [ev,cur.bridge.same] at ge
    rw [← add_one_eq_succ (h.sub _ (by omega) ((h.rank _ (by omega)).1.trans sm))] at cap
    exact (ge.trans cap).not_gt (add_lt_add_left _ ((by decide : one < omega one).trans_le step))
  rw [level,(output h hh kl ((rank_at_child h mem).trans sm)).1,lev_psi,lev_psi] at ge
  apply ge.not_gt
  by_cases low : entry M 1 (d+s+u) ≤ entry M 1 (d+s+z')
  · obtain ⟨b,gd,lt,mid,gt⟩ := CountedSpan.zero_path_guard H hv ht h hh ctx rise eq last v gap slot cnt
      cur.bridge cur.old cur.path leaf bot ch low
    have := (le1_window gd.2.1 (row_one gd)).mp gd _ (row_one gd) (.refl _) lt.ne'
    exact (child_ceiling H h hh prior gd child small sm
      ((child_mid H.std ch child late).trans_lt (mid.trans_lt this))
      ((child_mid H.std ch child late).trans mid)).trans_lt gt
  have big := strict_ancestor H.std hv v.len f.size
    (par1_of_child (mem_children_iff.mp leaf).2 (lt_of_not_ge low))
  rw [← read_prefix H.std hv v.len (mem_children leaf).1 f.size.le (.inl
    (by rw [par_take M 1 _ v.len];exact par1_of_child (mem_children_iff.mp leaf).2 (lt_of_not_ge low))),
    cur.bridge.same] at big
  have le := (child_mid H.std ch child late).trans (zero_path_direct H.std cur.bridge gap cur.old leaf bot ch)
  rcases le.lt_or_eq with lt|e
  · exact (child_below_parent H h hh prior child small sm lt).trans big
  exact (same_level_bound H h hh prior cur.right.here (flat_zero H.std cur.right.here e.le child)
    e child small sm).trans_lt big





end ActivePath

#print axioms ActivePath.ZeroNode.direct
#print axioms ActivePath.ZeroNode.fresh_le
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
