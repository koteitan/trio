import Inverse.VaultReturnLayerFollow

/-! # A changing high child and the two ways its value can increase -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {A D F : List Nat} {l z' e : Nat}
namespace Layered

variable {L' : List T} {D' F' : List Nat} {w' : Nat}
set_option maxHeartbeats 950000 in
theorem Core.exposed (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (lower : Broad.BelowRank M rk (rk true a))
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (start : Opened M (x+z') (x+q) (x+u))
    (left : kids (M.take b) (x+z') = kids (M.take (x+u)) (x+z') ++
      (valuation (M.take b)).o (x+q)::L')
    (right : kids M (a+z') = kids (M.take (a+u)) (a+z') ++ (w'::F').map (valuation M).o)
    (tail : CL M (a+z') = CL (M.take (a+u)) (a+z') ++ w'::F')
    (order : (valuation (M.take b)).o (x+q) ≤ (valuation M).o w') : False := by
  have f := c.frame
  have := start.high
  have := start.old
  have := f.len
  have := f.size
  have := f.before
  have := (mem_children f.left).1
  have := cur.path.le
  have := f.gap.room
  have ch := start.child
  have := (mem_children ch).1
  have prev := cur.smaller
  have sm := prev.trans c.small
  have mem : w' ∈ CL M (a+z') := by simp [tail]
  have hl : a+z' < M.length := by omega
  have seen : x+q ∈ CL (M.take b) (x+z') := by
    obtain ⟨R,e⟩ := short_cl H.std hv f.len f.size.le (x+z')
    rw [e];exact List.mem_append_left _ start.counted
  have tall := tall_counted (Sibling.take H.std) (hv _ f.size).1.1 seen
    (by rw [entry_take M 1 (by omega),entry_take M 1 (by omega)];omega)
    (by rw [entry_take M 2 (by omega),start.bot];decide)
  rw [cur.target.same] at tall
  obtain ⟨mid,top⟩ := large_shape H h hh (fun nn l => c.prior nn (l.trans prev)) sm
    hl cur.right.here mem (tall_large tall order)
  have hc := child H.std f.gap.toLayer (by omega : q < u) ch
  have top' := (f.gap.bot _ (by omega : q < u)).trans start.bot
  have := f.gap.along z' q (by omega) (guard_child ch
    (le1_self ((mem_children ch).1.trans (mem_children ch).2)) (by omega))
  have high : entry M 1 (a+q) = entry M 1 (a+z')+1 := by omega
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hp := (mem_children_iff.mp (cl_mem_children mem)).2
  have := X.r1s _ _ hp
  have col' : col M (a+q) = col M w' := by
    rw [col_eq_entries,col_eq_entries,X.r0p _ _ hp,X.r0p _ _ (mem_children_iff.mp hc).2,
      high,top,top',show entry M 1 w' = entry M 1 (a+z')+1 by omega]
  have hidden : a+q ∉ CL (M.take (a+u)) (a+z') := by
    have map := f.link.cl _ (by omega : x < x+z') (by rw [List.length_take];omega)
    rw [show x+z'+(a-x)=a+z' by omega] at map
    rw [map]
    rintro h'
    obtain ⟨e,he,eq⟩ := List.mem_map.mp h'
    exact start.hidden ((show e = x+q by omega) ▸ he)
  have nb : TNB (M.take (x+u)) (x+q) := by
    intro e pe bad
    rw [par_take _ _ _ (by omega),(mem_children_iff.mp ch).2] at pe
    cases pe
    have := bump_e1 bad
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)] at this
    omega
  have pair := ((c.bound) _
    (cur.path.trans (anc0_of_child ch)) start.old nb).2
  rw [show x+q+(a-x)=a+q by omega] at pair
  have ix := (pair.upper.antisymm ((start.stable H.std hv f.len f.size left).symm.trans_le pair.le))
  have e := Broad.first_hidden H hv h hh sm lower prev.le hc high (by omega) f.gap.room
    hidden right tail col' (by rw [ix];exact (start.above H.std hv f.len f.size).trans_le order)
  subst w'
  obtain ⟨jump,cap⟩ := unseen_child H.std hc high (by omega : a+q < a+u) hidden
  have index := stable_jump_end H hv h hh sm hc jump (by omega) f.gap.room right
  obtain ⟨leaf,bot,_⟩ := start.leaf H.std (by omega)
  have nil := Walk.empty (sInvXJ_std (Sibling.take H.std).1 (Sibling.take H.std).2).1.toSInv
    (by rw [List.length_take];omega : a+q < (M.take (a+u)).length) cap
  exact order.not_gt (c.first_zero H hv ht h hh cur ch (by omega) leaf bot
    mem nil (index.symm.trans ix).le)




set_option maxHeartbeats 950000 in
theorem Core.gain (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (lower : Broad.BelowRank M rk (rk true a))
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (br : HighBranch M (x+z') (x+u))
    (deep : x+u ∉ children M (x+z'))
    (row : MatchedRow M x b a u z' q A D' F')
    (lose : ¬ Outrun (kids (M.take b) (x+z')) (kids M (a+z'))) :
    PastChange M rk x b a u q n true := by
  have f := c.frame
  have := f.len
  have := f.size
  have := cur.old
  have := f.gap.room
  have mem : a+q ∈ CL M (a+z') := by simp [row.right]
  have sm := (rank_at_child h mem).trans (cur.smaller.trans
    (c.small))
  rw [Divergence.kids,Divergence.kids,row.left,row.right,List.map_append,List.map_append,
    row.same,List.map_cons,List.map_cons] at lose
  have no := Outrun.cancel lose
  have le := head_le no
  refine ⟨sm,?_,le⟩
  change (valuation (M.take (a+u))).o (a+q) < (valuation M).o (a+q)
  by_contra! rev
  have pair := row.lower
  have same := le.antisymm (rev.trans pair.upper)
  have re := rev.antisymm (pair.upper.trans le)
  have left := same.trans (re.trans (of_not_not (fun ne => (le.trans rev).not_gt (pair.strict ne))))
  have base := still_row (Sibling.take (i:=b) H.std) (prior_part hv _)
    (by rw [List.length_take];omega : x+u ≤ (M.take b).length)
    (by rw [List.take_take,min_eq_left f.len.le,row.old] :
      CL ((M.take b).take (x+u)) (x+z') = A ++ [x+q]) row.left
    (by rw [List.take_take,min_eq_left f.len.le];exact left)
  rw [List.take_take,min_eq_left f.len.le] at base
  have right := still_row H.std hv f.gap.room.le row.peer row.right re
  obtain ⟨e,ch,path⟩ := child_toward br.path (by omega) (by omega)
  have old := path.le.lt_of_ne (by rintro rfl;contradiction)
  obtain ⟨mid,top⟩ := br.high _ ch old.le
  obtain ⟨hidden,fresh⟩ := opening H.std hv f.len f.size base ch old path (by omega)
  have := (mem_children ch).1
  obtain ⟨q',rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ e)
  have opened : Opened M (x+z') (x+q') (x+u) := ⟨ch,old,mid,top,hidden,fresh⟩
  have ne : D' ≠ [] := by
    rintro rfl
    obtain ⟨R,ed⟩ := short_cl H.std hv f.len f.size.le (x+z')
    have seen := List.mem_append_left R fresh
    rw [← ed,row.left,← row.old] at seen
    exact hidden seen
  cases D' with
  | nil => contradiction
  | cons e D' =>
    rw [List.map_cons] at base no
    have value := opened.slot H.std hv f.len f.size base
    rw [value] at base no
    have tail := fun win => no (by rw [same];exact Outrun.cons win _)
    cases F' with
    | nil => exact tail (.inl ⟨_,_,rfl⟩)
    | cons k' F' =>
      exact c.exposed H hv ht h hh lower cur opened base right
        (by rw [row.right,row.peer,List.append_assoc,List.singleton_append]) (head_le tail)


set_option maxHeartbeats 950000 in
theorem Core.active_call (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (lower : Broad.BelowRank M rk (rk true a))
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (br : HighBranch M (x+z') (x+u))
    (deep : x+u ∉ children M (x+z'))
    (lose : ¬ Outrun (kids (M.take b) (x+z')) (kids M (a+z'))) :
    ∃ q, RisingCall M rk x b a u n z' q := by
  have f := c.frame
  have := f.len
  have := f.size
  have := cur.old
  have := f.gap.room
  have bound := c.bound
  obtain ⟨w,A,D',F',up,old,row⟩ := zero_row H.std hv f bound cur.toZeroNode cur.more
  have gain := c.gain H hv ht h hh lower cur br deep row lose
  obtain ⟨e,ch,path⟩ := child_toward br.path (by omega) (by omega)
  have early := path.le.lt_of_ne (by rintro rfl;contradiction)
  have := (mem_children ch).1
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ e)
  refine ⟨q,ch,by omega,path,?_⟩
  have mem : a+w ∈ CL M (a+z') := by simp [row.right]
  by_cases eq' : w = q
  · subst w;exact .inl ⟨mem,gain⟩
  have lc := cl_mem_children (show x+w ∈ CL (M.take (x+u)) (x+z') by simp [row.old])
  rw [children_take,List.mem_filter] at lc
  have lt : w < q := by
    by_contra! le
    exact not_anc_sib ch lc.1 (by omega) (anc_between path _ (by omega) (by omega))
  obtain ⟨sub,_,nb⟩ := row.child cur.path
  have pt : PastNode M x u m w := ⟨sub,old,fun ha =>
    not_anc_sib lc.1 ch (by omega) (anc_between ha _ (by omega) (by omega)),nb⟩
  obtain ⟨end',rank,_⟩ := PastNode.until_child H hv h hh f bound pt ch (by omega) lt cur.path up gain
  exact .inr ⟨rank.trans (rank_at_child h mem),end'⟩


set_option maxHeartbeats 950000 in
theorem Core.split_call (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (pt : RisingCall M rk x b a u n z' q) :
    RisingIndex M rk x b a u n z' q ∨
    RisingOutput M rk x b a u n z' q := by
  have f := c.frame
  have := f.len
  have := f.size
  have := f.gap.room
  have := f.before
  have := pt.old
  have := (mem_children pt.child).1
  have := cur.path.le
  have := (mem_children f.left).1
  have bound := c.bound
  obtain ⟨mid,top⟩ := cur.all _ pt.child (by omega)
  have nb : TNB (M.take (x+u)) (x+q) := by
    intro j' hp bad
    rw [par_take _ _ _ (by omega),(mem_children_iff.mp pt.child).2] at hp
    cases hp
    have := bump_e1 bad
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)] at this
    omega
  have path := cur.path.trans (anc0_of_child pt.child)
  have peer := f.link.cl _ (by omega : x < x+q) (by rw [List.length_take];omega)
  rw [show x+q+(a-x)=a+q by omega] at peer
  have rightEmpty : CL (M.take (a+u)) (a+q) = [] ↔ CL (M.take (x+u)) (x+q) = [] := by
    simp [peer]
  rcases pt.step with ⟨mem,growth⟩|⟨rank,growth⟩
  case inr =>
    left
    refine ⟨growth,rank,rightEmpty.mp (of_not_not ?_)⟩
    intro nonempty
    have gain : (valuation (M.take (a+u))).v (a+q) < (valuation M).v (a+q) := growth.gain
    exact gain.ne (index_fixed H.std hv f.gap.room.le nonempty).symm
  have st := Sibling.take (i:=b) H.std
  have hl : x+q < (M.take b).length := by rw [List.length_take];omega
  have al := (mem_children (cl_mem_children mem)).2
  have order : (valuation (M.take b)).o (x+q) ≤ (valuation M).o (a+q) := growth.le
  have le := order
  rw [o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 hl,(output h hh al growth.small).1] at le
  by_cases nil : CL (M.take (x+u)) (x+q) = []
  · left
    have rank := (h.rank _ al).1
    have ge : (valuation (M.take b)).v (x+q) ≤ (valuation M).v (a+q) :=
      le_of_not_gt fun gt => le.not_gt (psi_lt_psi_z_iff.mpr (.inl gt))
    refine ⟨⟨rank.trans growth.small,?_,ge⟩,rank.trans (rank_at_child h mem),nil⟩
    have pair := (bound _ path (by omega) nb).2
    rw [show x+q+(a-x)=a+q by omega] at pair
    refine (pair.upper.trans ge).lt_of_ne ?_
    intro e
    have fix := (pair.upper.antisymm (ge.trans_eq e.symm))
    have vis := first_visible H.std hv f.len f.size pt.child mid top (by omega) pt.path nil
      ((of_not_not fun ne => (pair.strict ne).ne fix).symm.trans fix)
    exact order.not_gt (c.first_zero H hv ht h hh cur
      pt.child pt.old vis.leaf.1 vis.leaf.2.1 mem (rightEmpty.mpr nil) (e.symm.trans fix).le)
  have eqv := BranchBounds.equal_index H.std hv f bound path pt.old nb nil
  right
  refine ⟨growth,mem,nil,eqv,?_⟩
  apply no_outrun_below (cl_vals (consistent st.1 st.2) (hv _ f.size).1.1 hl)
    (earlier_row h hh al growth.small) _ (prior_raised_row H hv ht f.size pt.child (by omega) top)
  rw [← eqv] at le
  exact le_of_not_gt (fun gt => le.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,gt⟩)))




end Layered

#print axioms Layered.Core.active_call
#print axioms Layered.Core.split_call
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
