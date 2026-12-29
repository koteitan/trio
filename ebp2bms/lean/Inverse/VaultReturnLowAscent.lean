import Inverse.VaultReturnLowDescent

/-! # A closed low branch propagates back through a high grandchild -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem LowPair.span (H : Data M p) (h : Ready M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (slot : OldSlot M x b i k a u m E)
    (pt : LevelTrack M rk x b a u m l)
    (pair : LowPair M x b a r u l q) (y : LevelTail M x b a u l q D F)
    (change : Anc0 M (x+q) (x+u) ∨ (valuation (M.take (a+u))).o (a+q) < (valuation M).o (a+q)) :
    LowSpan M rk x b a u q := by
  have al := f.gap.size
  obtain ⟨A,ea,er,ed,ef⟩ := y.old
  have := pair.old
  have := (mem_children pair.left.child).1
  have mem : a+q ∈ CL M (a+l) := by simp [ef]
  have sm := (rank_at_child h mem).trans pt.smaller
  have suf := pair.suffixPath H.std y pt.suffixPath
  have path := pt.path.trans (anc0_of_child pair.left.child)
  have := path.le
  have right := (f.gap.same.ancestor pair.old.le (by omega : m ≤ q)
    (f.gap.same.depth pair.old)).mp path
  refine ⟨by omega,pair.old,suf _ (by omega) (by omega) ?_,pair.left.low,
    pair.right.zero H.std pair.right.child le_rfl,sm,change,y.high⟩
  apply last_path H.std al f.target (cl_mem_children f.right) (by omega) right pair.right.low suf
  obtain ⟨R,e⟩ := slot.right
  have ord := cl_sorted (M.take (a+u)) a
  rw [e] at ord ⊢
  intro j hj
  rcases List.mem_append.mp hj with hm|hm
  · exact ((List.pairwise_append.mp ord).2.2 _ hm _ List.mem_cons_self).le
  rw [List.mem_singleton.mp hm]

theorem CountedSpan.no_low_tail (H : Data M p) (hv : Prior M)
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
    (inner : GrandInner M (d+s) (d+t+1) a u m l)
    (pair : LowPair M (d+s) (d+t+1) a (r+1) u l q)
    (common : LeadingEq M (d+s) (d+t+1) a l q)
    (source : LeadingEq M (d+s) (d+t+1) i l q)
    {A : List Nat} (ea : CL (M.take (d+s+u)) (d+s+l) = A ++ [d+s+q]) : False := by
  have pt := cnt.track H hv h high
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have := pair.old
  have := (mem_children pair.left.child).1
  have := pt.path.le
  have hr := (last.path.move last.toVisit).rank.trans_lt ctx.small
  have sm := pt.smaller.trans hr
  obtain ⟨_,_,_,ed',_⟩ := cnt.tail.old
  have mem : d+s+l ∈ CL (M.take (d+t+1)) (d+s+m) := by simp [ed']
  have same := inner.sub.trans inner.same.symm
  obtain ⟨D',F',tail⟩ := pair.tail H hv safe h hh sm f pt common mem same ea
  have alt := cnt.low_continue H hv ht h hh ctx rise eq last v gap slot pt.toLevelPoint pair tail pt.change
  have low := pair.span H h f slot pt tail alt
  have end' := low.end_at H hv ht h hh ctx rise eq last v hz gap slot cnt sharp
    (pt.path.trans (anc0_of_child pair.left.child))
  obtain ⟨rfl,rfl⟩ := cnt.low_no_follow H hv ht h hh ctx rise eq last v gap slot pt.toLevelPoint pair tail
    end'.off end'.tie
  apply cnt.no_end H hv ht h hh ctx rise eq last v hz gap slot high
  obtain ⟨B,eb,_,ed,ef⟩ := tail.old
  refine ⟨fun path => end'.off (pair.continue_left H.std tail path end'.tie rfl),?_,
    fun out => ⟨(end'.finish out).1,fun sub => ?_⟩⟩
  · obtain ⟨D'',F'',e,_,fix⟩ := common.at_child H.std hv f.len f.size eb
    have st := Sibling.take (i:=d+t+1) H.std
    rw [o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 (mem_children (cl_mem_children mem)).2,
      (output h hh (by omega) sm).1,same,t2B,ed,ef,List.map_append,List.map_append,fix,
      List.map_singleton,List.map_singleton,end'.tie]
  have small := sub.trans (last.path.rank.trans_lt ctx.small)
  apply source.lower H hv safe h hh small pair.left mem f.size _ ed
  · have ch := v.start.child_inside H.std (by omega) pair.old pair.left.child
    have hz' := (e2_of_col (v.start _ pair.old)).trans (pair.left.zero H.std pair.left.child le_rfl)
    have hit : i+q ∈ CL M (i+l) := List.mem_filter.mpr ⟨ch,decide_eq_true (counted_zero hz')⟩
    exact (end'.finish out).2 ((rank_at_child h hit).trans sub)
  have src := pt.copy H.std v.start (by omega) (by omega) (cl_mem_children slot.first)
  obtain ⟨mid,top⟩ := v.source.high _ src.child (by omega)
  have on := (v.start.ancestor (by omega : l+1 ≤ u) (by omega : l ≤ l+1)
    (v.start.depth (by omega))).mp (anc0_of_child (cl_mem_children inner.left))
  have jump := src.jump H.std last.heart.zero mid top (by omega) (src.path.trans on)
  rw [upgraded h (by omega) ((h.rank _ (by omega)).1.trans small)
    (by have := par1_entry_lt src.par;omega) src.bot jump,inner.sub,cnt.stable.source]


#print axioms LowPair.span
#print axioms CountedSpan.no_low_tail
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
