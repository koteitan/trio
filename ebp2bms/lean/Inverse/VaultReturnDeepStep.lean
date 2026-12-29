import Inverse.VaultReturnDeepNode

/-! # Carry the failed comparison through a non-rising child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem FlatChild.final (hs : standard M)
    (ch : FlatChild M (x+l) c) (old : c < x+u) :
    ∃ q A, q < u ∧ FlatChild M (x+l) (x+q) ∧
      CL (M.take (x+u)) (x+l) = A ++ [x+q] := by
  have mem := zero_take ch.child (ch.zero hs ch.child le_rfl) old
  obtain ⟨A,e,ea⟩ := (nil_or_snoc _).resolve_left (List.ne_nil_of_mem mem)
  have order := cl_sorted (M.take (x+u)) (x+l)
  rw [ea] at mem order
  have ce : c ≤ e := by
    rcases List.mem_append.mp mem with h|h
    · exact ((List.pairwise_append.mp order).2.2 _ h _ List.mem_cons_self).le
    rw [List.mem_singleton.mp h]
  have he := cl_mem_children (show e ∈ CL (M.take (x+u)) (x+l) by simp [ea])
  rw [children_take,List.mem_filter] at he
  have := (mem_children he.1).1
  have : e < x+u := of_decide_eq_true he.2
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ e)
  exact ⟨q,A,by omega,⟨he.1,(child_mid hs ch.child he.1 ce).trans ch.low,ch.bot⟩,ea⟩


theorem DeepInside.next (H : Data M p) (hv : Prior M)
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
    (safe : PriorSafe M)
    (high : entry M 1 (d+s+l) = entry M 1 (d+s)+1)
    (cur : DeepInside M rk (d+s) (d+t+1) i a u m l z')
    (lo : FlatChild M (d+s+z') (d+s+q)) (old : q < u)
    {A : List Nat} (ea : CL (M.take (d+s+u)) (d+s+z') = A ++ [d+s+q]) :
    DeepNode M rk (d+s) (d+t+1) i a u m l q := by
  have pt := cur.toLevelTrack
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have := (mem_children lo.child).1
  have := pt.path.le
  have := pt.old
  have gd := le1_par1_up (le1_self (by omega)) pt.parent (by omega)
  have pair := FlatPair.make H.std gap f.before f.len f.size old gd lo
  obtain ⟨common,source⟩ := cur.toDeepNode.common H hv ht h hh ctx rise eq last v gap slot cnt high lo old
  obtain ⟨_,mem⟩ := cur.mem
  obtain ⟨_,prev⟩ := cur.prev
  have sm := pt.smaller.trans ((last.path.move last.toVisit).rank.trans_lt ctx.small)
  obtain ⟨D',F',tail⟩ := pair.tail H hv safe h hh sm f pt common mem prev cur.same ea
  have step := cnt.flat_continue H hv ht h hh ctx rise eq last v gap slot pt.toLevelPoint pair tail pt.change
  have srcchild := v.start.child_inside H.std (by omega) old lo.child
  have hz' := (e2_of_col (v.start _ old)).trans (lo.zero H.std lo.child le_rfl)
  have hit : i+q ∈ CL M (i+z') := List.mem_filter.mpr ⟨srcchild,decide_eq_true (counted_zero hz')⟩
  have fail : ¬ LevelEnd M rk (d+s) (d+t+1) i a u m q := by
    intro end'
    obtain ⟨rfl,rfl⟩ := cnt.flat_no_follow H hv ht h hh ctx rise eq last v gap slot pt.toLevelPoint pair tail
      end'.off end'.tie
    apply cur.fail
    obtain ⟨B,eb,_,ed,ef⟩ := tail.old
    refine ⟨fun path => end'.off (pair.continue_left H.std tail path end'.tie rfl),?_,
      fun out => ⟨(end'.finish out).1,fun sub => ?_⟩⟩
    · obtain ⟨D'',F'',e,_,fix⟩ := common.at_child H.std hv f.len f.size eb
      have st := Sibling.take (i:=d+t+1) H.std
      rw [o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 (mem_children (cl_mem_children mem)).2,
        (output h hh (by omega) sm).1,cur.same,t2B,ed,ef,List.map_append,List.map_append,fix,
        List.map_singleton,List.map_singleton,end'.tie]
    have small := sub.trans (last.path.rank.trans_lt ctx.small)
    have prevI : Before M p rk (rk true (i+z')) := fun nn lt => ctx.prior nn ((lt.trans sub).trans_le last.path.rank)
    have srcFlat : FlatChild M (i+z') (i+q) := by
      have mid := v.start.middle pt.old
      rw [if_pos gd] at mid
      have bot := (e2_of_col (v.start _ pt.old)).trans pt.zero
      have low := v.start.middle old
      have := lo.low
      exact ⟨srcchild,by split at low <;> omega,bot⟩
    apply source.flat_lower H hv h hh small srcFlat prevI mem f.size cur.source ed
    exact (end'.finish out).2 ((rank_at_child h hit).trans sub)
  rcases tail.advance_flat H h f slot pt pair step with low|⟨_,next⟩
  · exact (fail (low.end_at H hv ht h hh ctx rise eq last v hz gap slot cnt sharp
      (pt.path.trans (anc0_of_child lo.child)))).elim
  obtain ⟨_,_,er,ed,_⟩ := tail.old
  exact ⟨next,cur.under.trans (anc0_of_child lo.child),(rank_at_child h hit).trans cur.rank,
    ⟨_,by rw [ed];simp⟩,⟨_,by rw [er];simp⟩,fail⟩


#print axioms DeepInside.next
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
