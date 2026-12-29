import Inverse.VaultReturnOutputLive

/-! # A surviving change of output follows a counted high child and a return to its level -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {e : Nat}

structure LivePair (M : Mat) (x b a u z' q e : Nat) : Prop where
  old : e < u
  child : x+e ∈ children M (x+q)
  bot : entry M 2 (x+e) = 0
  same : entry M 1 (x+e) = entry M 1 (x+q)
  path : Anc0 M (x+e) (x+u)
  seen : a+e ∈ CL M (a+q)
  parent : par M 1 (a+e) = some (a+z')
  level : (valuation (M.take b)).v (x+e) = (valuation (M.take b)).v (x+q)
  equal : (valuation (M.take b)).v (x+e) = (valuation M).v (a+e)
  rev : (valuation (M.take b)).o (x+e) ≤ (valuation M).o (a+e)

theorem lower_pair_link (hs : standard M) (g : HeartMatch M x j r u)
    (size : j+u ≤ M.length)
    (cur : ZeroAbove M x (x+z')) (ch : x+q ∈ children M (x+z'))
    (high : entry M 1 (x+q) = entry M 1 (x+z')+1)
    (sub : x+e ∈ children M (x+q)) (low : entry M 1 (x+e) < entry M 1 (x+q))
    (old : e < u) : LowerLink M (j+z') (j+e) := by
  have := (mem_children ch).1
  have := (mem_children sub).1
  have := cur.high
  have gz := cur.guard
  have gq := guard_child ch gz (by omega)
  have mz := g.middle (by omega : z' < u)
  have mq := g.middle (by omega : q < u)
  have me := g.middle old
  rw [if_pos gz] at mz
  rw [if_pos gq] at mq
  have hq := g.child_inside hs size (by omega) ch
  have hk := g.child_inside hs size old sub
  split at me <;> exact .previous hq (.single hk (by omega)) (by omega)

set_option maxHeartbeats 1200000 in
theorem RisingOutput.pair (H : Data M p) (hv : Prior M)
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
    (pt : RisingCall M rk (d+s) (d+t+1) a u n z' q)
    (out : RisingOutput M rk (d+s) (d+t+1) a u n z' q)
    (stop : ∀ e, LowerChoice M (d+s) (d+t+1) i a u z' e → False) :
    ∃ e, LivePair M (d+s) (d+t+1) a u z' q e := by
  have f := cnt.frame
  have := pt.old
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have := (mem_children pt.child).1
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  obtain ⟨e,A,D',F',qe,old,row⟩ := out.row H.std hv f bound cur pt
  obtain ⟨mid,top⟩ := cur.all _ pt.child (by omega)
  obtain ⟨ch,_,bot⟩ := old_zero H.std top (show d+s+e ∈ CL (M.take (d+s+u)) (d+s+q) by simp [row.old])
  have active := out.active H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on cur pt row
  have rev := head_le (row.cancel out.lose)
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have same := (X.loc.2.1 _ _ top ch).eq_or_lt
  rcases same with same|low
  case inr =>
    have left : LowerLink M (d+s+z') (d+s+e) :=
      .previous pt.child (.single ch low.le) (by omega)
    apply (stop e _).elim
    refine ⟨by omega,old,left,
      lower_pair_link H.std gap.same gap.size.le cur.left pt.child mid ch low old,
      lower_pair_link H.std v.start (by omega) cur.left pt.child mid ch low old,
      bot,rev,.inl active,?_⟩
    intro _ j lo hi
    rw [show j=a+(j-a) by omega]
    exact (gap.same.ancestor (by omega) (by omega : e ≤ j-a)
      (gap.same.depth (by omega : j-a < u))).mp (anc_between active _ (by omega) (by omega))
  have mem : a+e ∈ CL M (a+q) := by simp [row.right]
  obtain ⟨peer,mr,_⟩ := pt.peer H.std f cur
  have gd := guard_child pt.child cur.left.guard (cur.left.high.trans (by omega))
  have ge := guard_child ch gd (by have := cur.left.high;omega)
  have eqe := gap.same.middle old
  have eqq := gap.same.middle pt.old
  rw [if_pos ge] at eqe
  rw [if_pos gd] at eqq
  have er := cl_mem_children mem
  have par := par1_same_of_eq (mem_children er).2 (mem_children_iff.mp er).2
    (by omega : entry M 1 (a+e) = entry M 1 (a+q))
    (par1_of_child (mem_children_iff.mp peer).2 (by omega))
  have jump := grand_jump H.std cur.left.here pt.child mid top ch same bot (by omega)
    ((anc0_of_child ch).trans (anc_between active _ (by omega) (by omega)))
  have eqL := left_jump H.std hv f.size (by omega) jump
  refine ⟨e,old,ch,bot,same,active,mem,par,eqL,?_,rev⟩
  have st := Sibling.take (i:=d+t+1) H.std
  have lower := lev_le_of_le rev
  rw [o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 (by rw [List.length_take];omega :
    d+s+e < (M.take (d+t+1)).length),(output h hh (by omega)
    ((rank_at_child h mem).trans out.gain.small)).1,lev_psi,lev_psi] at lower
  have rnk := cur.smaller.trans_le (last.path.move last.toVisit).rank
  have upper := grand_upper H hv ht h hh (fun nn sm => ctx.prior nn (sm.trans rnk)) (rnk.trans ctx.small)
    cur.right.here out.seen mr mem (by omega) ((e2_of_col (gap.same e old)).trans bot)
  exact lower.antisymm (upper.trans_eq (out.same.symm.trans eqL.symm))



def PairCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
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
    HighBranch M (d+s+z') (d+s+u) →
    (∀ e, LowerChoice M (d+s) (d+t+1) i a u z' e → False) →
    ( (∃ Q e, HighPivot M rk (a+z') (kids (M.take (d+t+1)) (d+s+z')) Q e ∧
          succ ((valuation M).v (a+z')) < lev e) ∨
      (∃ q, RisingCall M rk (d+s) (d+t+1) a u n z' q ∧
        ¬ Outrun (kids (M.take (d+t+1)) (d+s+z')) (kids M (a+z')) ∧
        RisingOutput M rk (d+s) (d+t+1) a u n z' q ∧
        ∃ e, LivePair M (d+s) (d+t+1) a u z' q e)) → False

theorem complete_of_pair (solve : PairCases) : Complete := by
  apply complete_of_last_node
  intro M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high on z' cur br stop fork
  apply solve M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high on z' cur br stop
  rcases fork with pivot|⟨q,pt,lose,out⟩
  · exact .inl pivot
  exact .inr ⟨q,pt,lose,out,out.pair H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on cur pt stop⟩

#print axioms complete_of_pair
#print axioms RisingOutput.pair
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
