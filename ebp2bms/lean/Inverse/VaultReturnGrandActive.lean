import Inverse.VaultReturnPastFollow

/-! # Find the changing call at the actual high child containing the first difference -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


structure RisingCall (M : Mat) (rk : Bool → Nat → Nat) (x b a u n l q : Nat) : Prop where
  child : x+q ∈ children M (x+l)
  old : q < u
  path : Anc0 M (x+q) (x+u)
  step : (a+q ∈ CL M (a+l) ∧ PastChange M rk x b a u q n true) ∨
    (rk false (a+q) < rk true (a+l) ∧ PastChange M rk x b a u q n false)

theorem AllRaised.active_call (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (br : HighBranch M (d+s+z') (d+s+u))
    (deep : d+s+u ∉ children M (d+s+z'))
    (lose : ¬ Outrun (kids (M.take (d+t+1)) (d+s+z')) (kids M (a+z'))) :
    ∃ q, RisingCall M rk (d+s) (d+t+1) a u n z' q := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := cur.old
  have := gap.size
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  obtain ⟨w,A,D',F',up,old,row⟩ := cur.row H.std hv f bound
  have gain := cur.gain H hv ht h hh ctx rise eq last v gap slot cnt br deep row lose
  obtain ⟨e,ch,path⟩ := child_toward br.path (by omega) (by omega)
  have early := path.le.lt_of_ne (by rintro rfl;contradiction)
  have := (mem_children ch).1
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d+s ≤ e)
  refine ⟨q,ch,by omega,path,?_⟩
  have mem : a+w ∈ CL M (a+z') := by simp [row.right]
  by_cases eq' : w = q
  · subst w;exact .inl ⟨mem,gain⟩
  have lc := cl_mem_children (show d+s+w ∈ CL (M.take (d+s+u)) (d+s+z') by simp [row.old])
  rw [children_take,List.mem_filter] at lc
  have lt : w < q := by
    by_contra! le
    exact not_anc_sib ch lc.1 (by omega) (anc_between path _ (by omega) (by omega))
  obtain ⟨sub,_,nb⟩ := row.child cur.path
  have pt : PastNode M (d+s) u m w := ⟨sub,old,fun ha =>
    not_anc_sib lc.1 ch (by omega) (anc_between ha _ (by omega) (by omega)),nb⟩
  obtain ⟨end',rank,_⟩ := pt.until_child H hv h hh f bound ch (by omega) lt cur.path up gain
  exact .inr ⟨rank.trans (rank_at_child h mem),end'⟩

structure RisingIndex (M : Mat) (rk : Bool → Nat → Nat) (x b a u n l q : Nat) : Prop where
  gain : PastChange M rk x b a u q n false
  small : rk false (a+q) < rk true (a+l)
  empty : CL (M.take (x+u)) (x+q) = []

structure RisingOutput (M : Mat) (rk : Bool → Nat → Nat) (x b a u n l q : Nat) : Prop where
  gain : PastChange M rk x b a u q n true
  seen : a+q ∈ CL M (a+l)
  old : CL (M.take (x+u)) (x+q) ≠ []
  same : (valuation (M.take b)).v (x+q) = (valuation M).v (a+q)
  lose : ¬ Outrun (kids (M.take b) (x+q)) (kids M (a+q))

set_option maxHeartbeats 900000 in
theorem AllRaised.split_call (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (pt : RisingCall M rk (d+s) (d+t+1) a u n z' q) :
    RisingIndex M rk (d+s) (d+t+1) a u n z' q ∨
    RisingOutput M rk (d+s) (d+t+1) a u n z' q := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := f.before
  have := pt.old
  have := (mem_children pt.child).1
  have := cur.path.le
  have := slot.pos
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  obtain ⟨mid,top⟩ := cur.all _ pt.child (by omega)
  have nb : TNB (M.take (d+s+u)) (d+s+q) := by
    intro j' hp bad
    rw [par_take _ _ _ (by omega),(mem_children_iff.mp pt.child).2] at hp
    cases hp
    have := bump_e1 bad
    rw [entry_take M 1 (by omega),entry_take M 1 (by omega)] at this
    omega
  have path := cur.path.trans (anc0_of_child pt.child)
  have peer := f.link.cl _ (by omega : d+s < d+s+q) (by rw [List.length_take];omega)
  rw [show d+s+q+(a-(d+s))=a+q by omega] at peer
  have rightEmpty : CL (M.take (a+u)) (a+q) = [] ↔ CL (M.take (d+s+u)) (d+s+q) = [] := by
    simp [peer]
  rcases pt.step with ⟨mem,growth⟩|⟨rank,growth⟩
  case inr =>
    left
    refine ⟨growth,rank,rightEmpty.mp (of_not_not ?_)⟩
    intro nonempty
    have gain : (valuation (M.take (a+u))).v (a+q) < (valuation M).v (a+q) := growth.gain
    exact gain.ne (index_fixed H.std hv gap.size.le nonempty).symm
  have st := Sibling.take (i:=d+t+1) H.std
  have hl : d+s+q < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have al := (mem_children (cl_mem_children mem)).2
  have order : (valuation (M.take (d+t+1))).o (d+s+q) ≤ (valuation M).o (a+q) := growth.le
  have le := order
  rw [o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 hl,(output h hh al growth.small).1] at le
  by_cases nil : CL (M.take (d+s+u)) (d+s+q) = []
  · left
    have rank := (h.rank _ al).1
    have ge : (valuation (M.take (d+t+1))).v (d+s+q) ≤ (valuation M).v (a+q) :=
      le_of_not_gt fun gt => le.not_gt (psi_lt_psi_z_iff.mpr (.inl gt))
    refine ⟨⟨rank.trans growth.small,?_,ge⟩,rank.trans (rank_at_child h mem),nil⟩
    have pair := (bound _ path (by omega) nb).2
    rw [show d+s+q+(a-(d+s))=a+q by omega] at pair
    refine (pair.upper.trans ge).lt_of_ne ?_
    intro e
    have fix := (pair.upper.antisymm (ge.trans_eq e.symm))
    have vis := first_visible H.std hv f.len f.size pt.child mid top (by omega) pt.path nil
      ((of_not_not fun ne => (pair.strict ne).ne fix).symm.trans fix)
    exact order.not_gt (cur.first_zero H hv ht h hh ctx rise eq last v gap slot cnt
      pt.child pt.old vis.leaf.1 vis.leaf.2.1 mem (rightEmpty.mpr nil) (e.symm.trans fix).le)
  have eqv := bound.equal_index H.std hv f path pt.old nb nil
  right
  refine ⟨growth,mem,nil,eqv,?_⟩
  apply no_outrun_below (cl_vals (consistent st.1 st.2) (hv _ f.size).1.1 hl)
    (earlier_row h hh al growth.small) _ (prior_raised_row H hv ht f.size pt.child (by omega) top)
  rw [← eqv] at le
  exact le_of_not_gt (fun gt => le.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,gt⟩)))



def NestedFork := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  PriorSafe M → ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Broad.Stage M p n rk d j t s true → Broad.Sharp M rk (rk true (j+s)) →
  ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
  ∀ i k a L P w, LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w →
  ∀ r u, FinalReplay M (d+s) (j+s) (d+t+1) i a r u P →
    HeartGap M (d+s) a (r+1) u →
  ∀ m E, OldSlot M (d+s) (d+t+1) i k a u m E →
  ∀ l D F, CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F →
    entry M 1 (d+s+l) = entry M 1 (d+s)+1 →
  Anc0 M (d+s+m) (d+s+u) →
  ∀ z', AllRaised M rk (d+s) (d+t+1) i a u m l z' →
    HighBranch M (d+s+z') (d+s+u) → ( (∃ Q e, HighPivot M rk (a+z') (kids (M.take (d+t+1)) (d+s+z')) Q e ∧
          succ ((valuation M).v (a+z')) < lev e) ∨
      (∃ q, RisingCall M rk (d+s) (d+t+1) a u n z' q ∧
        (RisingIndex M rk (d+s) (d+t+1) a u n z' q ∨
         RisingOutput M rk (d+s) (d+t+1) a u n z' q))) → False

theorem complete_of_nested_fork (solve : NestedFork) : Complete := by
  apply complete_of_nested_raised
  intro M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high on z' cur br
  apply solve M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high on z' cur br
  by_cases win : Outrun (kids (M.take (d+t+1)) (d+s+z')) (kids M (a+z'))
  · exact .inl (cur.toZeroTrack.pivot H hv safe h hh cur.target cnt.frame.size ctx.prior
      ctx.lower sharp ctx.small (last.path.move last.toVisit).rank win)
  have deep := fun leaf => win (cur.direct_win H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on br leaf)
  obtain ⟨q,pt⟩ := cur.active_call H hv ht h hh ctx rise eq last v gap slot cnt br deep win
  exact .inr ⟨q,pt,cur.split_call H hv ht h hh ctx rise eq last v gap slot cnt pt⟩

#print axioms complete_of_nested_fork
#print axioms AllRaised.active_call
#print axioms AllRaised.split_call
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
