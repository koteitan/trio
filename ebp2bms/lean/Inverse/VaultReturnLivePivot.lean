import Inverse.VaultReturnLiveFresh

/-! # Every maximal active comparison gives a new high pivot at a smaller rank -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {e : Nat}
namespace ActivePath


set_option maxHeartbeats 950000 in
theorem ZeroNode.win (H : Data M p) (hv : Prior M)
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
    (stop : ∀ e, z' < e → ¬ ZeroNode M rk (d+s) (d+t+1) i a u m l e)
    (safe : PriorSafe M) :
    Outrun (kids (M.take (d+t+1)) (d+s+z')) (kids M (a+z')) := by
  by_contra lose
  have f := cnt.frame
  have := f.len
  have := f.size
  have := cur.old
  have more : z'+1 < u := by
    by_contra! le
    have eq' : d+s+u = d+s+z'+1 := by omega
    have sub := cur.active
    rw [eq'] at sub
    have seen := child_of_grand (Sibling.take (i:=d+s+u+1) H.std)
      (by rw [entry_take M 2 (by omega),cur.left.here])
      (anc0_to_take sub (by omega)) (by rw [List.length_take];omega)
    rw [← eq'] at seen
    have child := cl_mem_children seen
    rw [children_take,List.mem_filter] at child
    exact cur.direct H hv ht h hh ctx rise eq last v hz gap slot cnt sharp lose child.1 seen
  obtain ⟨j',hj,ha⟩ := child_toward cur.active (by omega) (by omega)
  have := (mem_children hj).1
  have := ha.le
  by_cases bot : entry M 2 j' = 0
  · rcases ha.le.lt_or_eq with old|rfl
    · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d+s ≤ j')
      obtain ⟨A,ea⟩ := last_on_path (zero_take hj bot old) ha
      have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
      obtain ⟨D',F',row⟩ := bound.row H.std hv f cur.path ea
      exact stop _ (by omega : z' < e) (cur.child_step H hv ht h hh ctx rise eq last v hz gap slot cnt sharp
        hj bot (by omega) ha (head_le (row.cancel lose)))
    exact cur.direct H hv ht h hh ctx rise eq last v hz gap slot cnt sharp lose hj (zero_take hj bot (by omega))
  apply lose
  apply AllRaised.win H hv ht h hh ctx rise eq last v hz gap slot cnt sharp _ stop safe
  refine ⟨cur,more,anc_between cur.active _ (by omega) (by omega),cur.bridge,?_⟩
  intro e ch old
  have le : e ≤ j' := le_of_not_gt fun lt =>
    not_anc_sib hj ch lt.ne (anc_between ha _ lt.le old.le)
  have ne : entry M 2 e ≠ 0 := fun zero =>
    bot (ZeroChild.zero H.std ⟨ch,cur.left.here,zero⟩ hj le)
  have up := lt_of_not_ge (fun lo => ne (flat_zero H.std cur.left.here lo ch))
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := X.z2 e
  have := X.r1s _ _ (mem_children_iff.mp ch).2
  exact ⟨by omega,by omega⟩

theorem start (hs : standard M) (gap : HeartGap M x a r u)
    (cur : Cut.AllRaised M rk x b i a u m l z') (active : Anc0 M (x+z') (x+u)) :
    ZeroNode M rk x b i a u m l z' := by
  have left : ZeroAbove M x (x+z') := ⟨cur.left.guard,cur.left.high,cur.left.here⟩
  have right : ZeroAbove M a (a+z') := ⟨cur.right.guard,cur.right.high,cur.right.here⟩
  refine ⟨⟨cur.path,cur.old,cur.smaller,cur.high,left,right,cur.mem,active,?_⟩,
    left,right,cur.target.offset,cur.target.copy⟩
  intro v lo old path bot k p jump hp lt
  have := gap.size
  have sub := (gap.same.ancestor old.le lo (gap.same.depth old)).mp
    (anc_between path _ (by omega) (by omega))
  left
  apply cur.right.shallow_parent hs sub _ (by omega) jump hp
  obtain ⟨q,hq,_,col',_⟩ := upg_spec jump
  rw [hp] at hq
  cases hq
  have before := prior_guard sub (by omega) hp lt
  have := anc0_e0_lt (row_one before) lt.ne
  have := e0_of_col col'
  omega

end ActivePath



def InnerPivotCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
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
  ∀ z', ActivePath.ZeroNode M rk (d+s) (d+t+1) i a u m l z' →
    (∀ e, z' < e → ¬ ActivePath.ZeroNode M rk (d+s) (d+t+1) i a u m l e) →
    Outrun (kids (M.take (d+t+1)) (d+s+z')) (kids M (a+z')) →
    ∀ Q e, HighPivot M rk (a+z') (kids (M.take (d+t+1)) (d+s+z')) Q e →
      succ ((valuation M).v (a+z')) < lev e → False

theorem complete_of_inner_pivot (solve : InnerPivotCases) : Complete := by
  apply complete_of_nested_raised
  intro M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high on first origin br
  have init := ActivePath.start H.std gap origin br.path
  obtain ⟨z',cur,stop⟩ := last_bounded
    (R:=ActivePath.ZeroNode M rk (d+s) (d+t+1) i a u m l) (u:=u) init (fun _ pt => pt.old)
  have win := cur.win H hv ht h hh ctx rise eq last v hz gap slot cnt sharp stop safe
  obtain ⟨Q,e,pivot,gt⟩ := cur.toZeroTrack.pivot H hv safe h hh cur.bridge cnt.frame.size ctx.prior
    ctx.lower sharp ctx.small (last.path.move last.toVisit).rank win
  exact solve M p H hv ht safe rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high on z' cur stop win Q e pivot gt

#print axioms complete_of_inner_pivot
#print axioms ActivePath.ZeroNode.win
#print axioms ActivePath.start
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
