import Inverse.VaultReturnDirectFloor

/-! # The first difference below the final bottom-zero path begins with a high child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem direct_peer (hs : standard M) (gap : HeartGap M x a r u) (old : l < u)
    (child : x+u ∈ children M (x+l)) (ha : Anc0 M (a+l) (a+u)) :
    a+u ∈ children M (a+l) := by
  obtain ⟨j',hj,hp⟩ := child_toward ha (by omega) gap.size
  have X := (sInvXJ_std hs.1 hs.2).1
  have := X.r0p _ _ (mem_children_iff.mp child).2
  have := X.r0p _ _ (mem_children_iff.mp hj).2
  have := gap.same.depth old
  have drop := gap.drop
  rw [entry_col M (a+u)] at drop
  simp only [TRIO.collt,heartCol] at drop
  obtain rfl : j' = a+u := by by_contra ne;have := anc0_e0_lt hp ne;omega
  exact hj

set_option maxHeartbeats 800000 in
theorem AllRaised.direct_high (H : Data M p) (hv : Prior M)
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
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (safe : PriorSafe M) (leaf : d+s+u ∈ children M (d+s+z')) :
    entry M 2 (d+s+u) = 1 := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := cur.old
  have := (sInvXJ_std H.std.1 H.std.2).1.z2 (d+s+u)
  by_contra bad
  have bot : entry M 2 (d+s+u) = 0 := by omega
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  obtain ⟨q,A,D',F',up,old,row⟩ := cur.row H.std hv f bound
  have st := Sibling.take (i:=d+t+1) H.std
  have hl : d+s+u < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have good := (hv _ f.size).1.1
  have level := o_cl_eq (consistent st.1 st.2) good hl
  obtain ⟨_,mem⟩ := cur.mem
  have source : ZeroChild M (d+s+z') (d+s+u) := ⟨leaf,cur.left.here,bot⟩
  have low : (valuation (M.take (d+t+1))).v (d+s+u) ≤ succ ((valuation M).v (a+z')) := by
    have e := source.level H.std hv safe f.size mem v.len Iff.rfl cur.target.same
    rw [level,lev_psi] at e
    rcases lt_or_ge (entry M 1 (d+s+z')) (entry M 1 (d+s+u)) with hi|lo
    · exact (e.1 hi).le
    exact (e.2 lo).trans (lt_succ_iff.mpr le_rfl).le
  obtain ⟨j',mem,late,ge⟩ := cur.direct_floor H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on leaf row up
    (zero_take leaf bot (by omega)) (good.ot_v _ hl) (by rw [level,lev_psi]) low
  have path := last.path.move last.toVisit
  have rank := cur.smaller.trans_le path.rank
  have sm := rank.trans ctx.small
  have prior : Before M p rk (rk true (a+z')) := fun nn lt => ctx.prior nn (lt.trans rank)
  have child := cl_mem_children mem
  have kl := (mem_children child).2
  have small := (h.rank _ kl).1.trans (rank_at_child h mem)
  have ch := direct_peer H.std gap cur.old leaf (anc_between (anc0_of_child child) _ (by omega) late)
  apply ge.not_gt
  by_cases low : entry M 1 (d+s+u) ≤ entry M 1 (d+s+z')
  · obtain ⟨b,gd,lt,mid,gt⟩ := cnt.zero_path_guard H hv ht h hh ctx rise eq last v gap slot
      cur.target cur.old cur.path leaf bot ch low
    have := (le1_window gd.2.1 (row_one gd)).mp gd _ (row_one gd) (.refl _) lt.ne'
    exact (child_ceiling H h hh prior gd child small sm
      ((child_mid H.std ch child late).trans_lt (mid.trans_lt this))
      ((child_mid H.std ch child late).trans mid)).trans_lt gt
  have big := strict_ancestor H.std hv v.len f.size
    (par1_of_child (mem_children_iff.mp leaf).2 (lt_of_not_ge low))
  rw [← read_prefix H.std hv v.len (mem_children leaf).1 f.size.le (.inl
    (by rw [par_take M 1 _ v.len];exact par1_of_child (mem_children_iff.mp leaf).2 (lt_of_not_ge low))),
    cur.target.same] at big
  have le := (child_mid H.std ch child late).trans (zero_path_direct H.std cur.target gap cur.old leaf bot ch)
  rcases le.lt_or_eq with lt|e
  · exact (child_below_parent H h hh prior child small sm lt).trans big
  exact (same_level_bound H h hh prior cur.right.here (flat_zero H.std cur.right.here e.le child)
    e child small sm).trans_lt big



theorem AllRaised.branch (H : Data M p) (hv : Prior M)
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
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (safe : PriorSafe M) : HighBranch M (d+s+z') (d+s+u) := by
  refine ⟨cur.toZeroNode.active H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on,?_⟩
  intro e ch le
  rcases le.lt_or_eq with lt|rfl
  · exact cur.all _ ch lt
  have top := cur.direct_high H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on safe ch
  have mid := (sInvXJ_std H.std.1 H.std.2).1.r1s _ _ (mem_children_iff.mp ch).2
  have gt := lt_of_not_ge (fun low => (by have := flat_zero H.std cur.left.here low ch;omega : False))
  exact ⟨by omega,top⟩

def NestedRaisedCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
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
    HighBranch M (d+s+z') (d+s+u) → False

theorem complete_of_nested_raised (solve : NestedRaisedCases) : Complete := by
  apply complete_of_active_raised
  intro M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high on z' cur
  exact solve M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high on z' cur
    (cur.branch H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on safe)

#print axioms AllRaised.branch
#print axioms complete_of_nested_raised
#print axioms AllRaised.direct_high
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
