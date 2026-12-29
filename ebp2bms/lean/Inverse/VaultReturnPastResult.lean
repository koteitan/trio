import Inverse.VaultReturnPastSource

/-! # The two possible terminal positions force equality of indices and strict growth at the root -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


set_option maxHeartbeats 800000 in
theorem PastStop.result (H : Data M p) (hv : Prior M)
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
    (off : ¬ Anc0 M (d+s+m) (d+s+u)) (stop : PastStop M rk (d+s) (d+t+1) a u m q) :
    (valuation (M.take (d+t+1))).v (d+s+q) = (valuation M).v (a+q) ∧
    (valuation (M.take (d+t+1))).o (d+s+m) < (valuation M).o (a+m) := by
  obtain ⟨pt,bot,where'⟩ := stop
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := last.heart.before
  have := pt.old
  have := pt.path.le
  have := slot.pos
  have il : i+u < M.length := by omega
  have sm := last.path.rank.trans_lt ctx.small
  have hr := (last.path.move last.toVisit).rank.trans_lt ctx.small
  have sub := pt.rank H.std hv h.rank v.start il.le slot.first bot
  have right := pt.rank H.std hv h.rank gap.same gap.size.le f.right bot
  have finish (le : (valuation (M.take (d+t+1))).o (d+s+m) ≤ (valuation M).o (i+m))
      (ne : (valuation M).o (i+m) ≠ (valuation M).o (a+m)) :
      (valuation (M.take (d+t+1))).o (d+s+m) < (valuation M).o (a+m) :=
    le.trans_lt ((slot.sub.trans slot.high).lt_of_ne ne)
  rcases where' with ⟨end',low⟩|⟨ex,up,run⟩
  · have res := low.end_at H hv ht h hh ctx rise eq last v hz gap slot cnt sharp pt.path
    obtain ⟨ne,src⟩ := res.finish off
    have left := o_cl_eq (consistent (Sibling.take H.std).1 (Sibling.take H.std).2) (hv _ f.size).1.1
      (by rw [List.length_take];omega : d+s+q < (M.take (d+t+1)).length)
    have tie := congrArg lev res.tie
    have le := lev_le_of_le (src sub)
    rw [left,(output h hh (by omega) (right.trans hr)).1,lev_psi,lev_psi] at tie
    rw [left,(output h hh (by omega) (sub.trans sm)).1,lev_psi,lev_psi] at le
    refine ⟨tie,finish ?_ ne⟩
    have next := branch_boundary f.left pt.path (anc_between f.source.path _ (by omega) (by omega))
      (by omega) (by rw [end'] at off;exact off)
    have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
    have root : (valuation (M.take (d+s+u))).v (d+s) = (valuation (M.take (d+t+1))).v (d+s) := by
      obtain ⟨A,ea⟩ := slot.left
      have take : (M.take (d+t+1)).take (d+s+u) = M.take (d+s+u) := by
        rw [List.take_take,min_eq_left v.len.le]
      rw [← take] at ea ⊢
      exact (extend (Sibling.take H.std) (prior_part hv _) (by rw [List.length_take];omega)
        ea).choose_spec.2.2.symm
    have link := Broad.Chase.branchStep H.std hv h ctx.window rise ctx.small last.path v.start
      il.le v.long (root.trans eq.symm)
    have abs := last.path.absorbs H h hh ctx.prior ctx.small rise.bottom
    rw [eq] at abs link
    have sa := (h.rank _ last.size).1.trans hr
    have gt := strict_guard h last.heart.guard last.heart.before.ne' sa
    exact f.compare_source H hv h hh bound end' pt.path
      (by rw [end'];exact next) root link v.start il
      (h.sub _ (by omega) ((h.rank _ (by omega)).1.trans sm)) (h.sub _ last.size sa)
      abs.2.1 gt le ((rank_at_child h slot.first).trans sm)
  have old := run.inside
  have src := ex.copy H.std v.start pt.old (by omega) il.le
  have next := (v.start.child_iff H.std (by omega) il.le old).mp run.left
  obtain ⟨mid,top⟩ := v.source.high _ next (by omega)
  have jump := src.forward H.std last.heart.zero next mid top
  obtain ⟨small,jump'⟩ := src.rank_forward H.std h sm sub jump (by omega)
  obtain ⟨z'',len,end'⟩ := index_trail_from H hv ht h hh ctx rise eq last v hz gap slot sharp
      (by omega) run next small
  have bound := end'.trail.bound
  have tgt := ex.copy H.std gap.same pt.old (by omega) gap.size.le
  obtain ⟨mid',top'⟩ := v.target.high _ run.right (by omega)
  have jump2 := tgt.forward H.std last.heart.bottom run.right mid' top'
  have tval := (tgt.rank_forward H.std h hr right jump2 (by omega)).2
  have lval := left_jump H.std hv f.size (by omega) up
  refine ⟨lval.trans (bound.eq.trans tval.symm),finish ?_ (fun same =>
    slot.after_exit H hv ht h hh ctx rise eq last v hz gap same (by omega) end')⟩
  by_contra! gt
  have small' := cnt.exit_strict H hv h hh ctx rise eq last v gap slot ex pt.old gt run.left up
  rw [lval,jump'] at small'
  exact small'.not_ge bound.le


#print axioms PastStop.result
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
