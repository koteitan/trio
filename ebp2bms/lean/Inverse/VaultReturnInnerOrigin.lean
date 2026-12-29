import Inverse.VaultReturnInnerVisit

/-! # A guard below the index of any lowered exit -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l : Nat}

set_option maxHeartbeats 1500000 in
theorem CountedSpan.guard_at_exit (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    {depth : Nat}
    (left : entry M 0 (d+s+u) = entry M 0 (d+s)+depth)
    (right : entry M 0 (a+u) = entry M 0 a+depth)
    (pt : ExitPoint M (d+s) (d+s+m) (d+s+u))
    (high : entry M 1 (d+s) < entry M 1 (a+u)) :
    ∃ b, TRIO.le1 M b a ∧ entry M 1 (a+u) ≤ entry M 1 b ∧
      (valuation M).v b < (valuation (M.take (d+t+1))).v (d+s+u) := by
  have g := ctx.window
  have := g.size
  have := g.before
  have := ctx.within
  have f := cnt.frame
  have := slot.inside
  have := slot.pos
  have := v.len
  have := f.size
  have := gap.size
  have := v.long
  have zero := (g.same s ctx.within).2.2.trans rise.bottom
  have mid := T0H10Core.par1_row_eq_succ (sInvXJ_std H.std.1 H.std.2).1.r1s pt.par
  have all := last.path.move last.toVisit
  obtain ⟨i',k',a',q,B,P',w',r',t',path,step,tail,replay,long,bound⟩ :=
    Broad.Chase.origin_at_depth H.std hv h g rise ctx.small all left mid pt.bot v.finish.toFit gap.size right high
  obtain ⟨b,hb,eb,ev⟩ := tail.guard_from (le1_self step.size)
  refine ⟨b,hb,bound.trans_eq eb.symm,?_⟩
  rw [ev]
  by_contra! low
  obtain ⟨_,_,actual,short⟩ := Broad.Chase.replay H.std hv h g rise ctx.small path
  have := actual.toFit.maximal replay.same replay.size
  have := replay.size
  have sm := path.rank.trans_lt ctx.small
  have sm' := step.smaller.trans sm
  have prev : Before M p rk (rk true i') := fun nn lt => ctx.prior nn (lt.trans_le path.rank)
  have pre : Before M p rk (rk true a') := fun nn lt => prev nn (lt.trans step.smaller)
  have lt := (tail.absorbs H h hh pre sm' step.next.bottom).2.1.trans_lt cnt.stable.above
  obtain ⟨A,ea⟩ := slot.left
  obtain ⟨R,full⟩ := (path.move step).sublist
  have hi : i' < M.length := by omega
  have hy : j+s < M.length := by omega
  have ot := h.sub _ hi ((h.rank _ hi).1.trans sm)
  have base := h.sub _ hy ((h.rank _ hy).1.trans ctx.small)
  have len := step.bound H.std hv replay gap.pos long.le v.len.le f.size.le base ot path
  rw [Divergence.kids,ea,List.length_map,List.length_append,List.length_singleton] at len
  obtain ⟨hm,top⟩ := f.source.high _ pt.child (by omega)
  have par := par1_of_child (mem_children_iff.mp pt.child).2 (by omega)
  have guard := le1_par1_up (le1_self (by omega : d+s < M.length)) par (mem_children pt.child).2
  have mid' := replay.same.middle (by omega : m < t')
  rw [if_pos guard,hm] at mid'
  have := replay.same.base (by omega) (by omega)
  have root (l : Nat) (ml : m < l) (ll : l ≤ u+1) :
      (valuation (M.take (d+s+l))).v (d+s) = (valuation M).v (j+s) := by
    rw [eq,read_prefix H.std hv (by omega : d+s+m < d+s+l) (mem_children pt.child).1 (by omega)
      (.inl (by rw [par_take M 1 _ (by omega)];exact par)),
      read_prefix H.std hv (by omega : d+s+m < d+t+1) (mem_children pt.child).1 f.size.le
        (.inl (by rw [par_take M 1 _ (by omega)];exact par))]
  have copy := Broad.Chase.branchStep H.std hv h g rise ctx.small path (r:=r')
    (fun _ h' => replay.same _ (by omega)) (by omega) (by omega) (root (u+1) (by omega) le_rfl)
  have := (mem_children (cl_mem_children step.child)).1
  have := step.later
  have := tail.road.1.le
  have abs := path.absorbs H h hh ctx.prior ctx.small rise.bottom
  have ge := abs.2.1
  rw [eq] at copy abs
  apply step.exit_conflict H hv ht h hh prev sm pt zero f.source (by omega) f.size
    full ea (by omega) lt low copy replay.same long replay.size (by omega) (by omega)
    ((e2_of_col (replay.same _ (by omega : m < t'))).trans top) abs.2.1 abs.2.2 cnt.stable.left
  · have above := (ge.trans step.ge).trans_lt lt
    rw [Broad.Chase.index H.std hv h g rise ctx.small path (r:=r') (fun _ h' => replay.same _ (by omega))
      (by omega) v.long (by omega) guard (by rw [cnt.stable.short];exact above.le),cnt.stable.short]
    exact le_shf_self base ot ge ((hv _ f.size).1.1.ot_v _ (by rw [List.length_take];omega)) above.le
  have sizes (z) (pos : 0 < z) (le : z ≤ u) :
      (CL (M.take (i'+z)) i').length = (CL (M.take (d+s+z)) (d+s)).length := by
    simpa only [Divergence.kids,List.length_map] using congrArg List.length (replay.rows z pos (by omega))
  have same := sizes u gap.pos le_rfl
  rw [ea] at same
  rcases nil_or_snoc (CL (M.take (i'+u)) i') with nil|⟨D,e,ed⟩
  · simp [nil] at same
  have sub : HeartMatch M (d+s) i' r' u := fun _ he => replay.same _ (by omega)
  obtain ⟨m',_,_,em,ee⟩ := sub.last_slot H.std hv (by omega) (by omega) sizes ea ed
  rw [ed,List.length_append,List.length_append,List.length_singleton,List.length_singleton] at same
  exact ⟨D,by rw [ed,show e = i'+m by omega],by omega⟩

#print axioms CountedSpan.guard_at_exit
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
