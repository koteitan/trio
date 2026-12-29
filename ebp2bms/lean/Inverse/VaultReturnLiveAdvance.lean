import Inverse.VaultReturnLiveStep

/-! # All active steps preserve the equality of indices -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {e : Nat}
namespace ActivePath


set_option maxHeartbeats 1200000 in
theorem ZeroNode.advance (H : Data M p) (hv : Prior M)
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
    (step : StepAcross M (d+s) a z' e) (old : e < u)
    (active : Anc0 M (d+s+e) (d+s+u))
    (rev : (valuation (M.take (d+t+1))).o (d+s+e) ≤ (valuation M).o (a+e))
    (prot : Protected M (d+s) (d+t+1) a u e) :
    ZeroNode M rk (d+s) (d+t+1) i a u m l e := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := slot.pos
  have := gap.size
  have := cur.path.le
  have := step.late
  have path := cur.path.trans step.source.path
  have bot := (e2_of_col (gap.same e old)).trans step.bot
  have peer := (gap.same.ancestor old.le (by omega : m ≤ e) (gap.same.depth old)).mp path
  have small := bottom_rank H.std hv h.rank slot.second peer (by omega) bot
  have hi : entry M 1 (d+s) < entry M 1 (d+s+e) := by
    by_contra! low
    have cut := (gap.same.ancestor (by omega) (by omega : e ≤ u-1) (gap.same.depth (by omega))).mp
      (anc_between active _ (by omega) (by omega))
    have span : LowSpan M rk (d+s) (d+t+1) a u e :=
      ⟨by omega,old,by rw [show a+u-1=a+(u-1) by omega];exact cut,low,bot,small,.inl active,rev⟩
    exact (span.end_at H hv ht h hh ctx rise eq last v hz gap slot cnt sharp path).off active
  have left : ZeroAbove M (d+s) (d+s+e) := ⟨step.source.up cur.left.guard hi,hi,step.bot⟩
  have me := gap.same.middle old
  rw [if_pos left.guard] at me
  have := gap.same.base gap.pos (by omega)
  have mid : entry M 1 (d+s+e) + entry M 1 a = entry M 1 (a+e) + entry M 1 (d+s) := by omega
  have right : ZeroAbove M a (a+e) := ⟨step.target.up cur.right.guard (by omega),by omega,bot⟩
  obtain ⟨j',ch⟩ := parent_of_path step.source.path (by omega) (by omega)
  refine ⟨⟨path,old,small,rev,left,right,⟨_,zero_take ch step.bot (by omega)⟩,active,prot⟩,
    left,right,mid,?_⟩
  intro q gd gt
  by_cases ne : q ≠ d+s+e
  · exact step.copy cur.bridge mid gd gt ne
  have := of_not_not ne
  subst q
  refine ⟨a+e,le1_self (by omega),mid,?_⟩
  have run := last.path.move last.toVisit
  have hr := run.rank.trans_lt ctx.small
  have sm := small.trans hr
  have st := Sibling.take (i:=d+t+1) H.std
  have lower := lev_le_of_le rev
  rw [o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 (by rw [List.length_take];omega :
    d+s+e < (M.take (d+t+1)).length),(output h hh (by omega) sm).1,lev_psi,lev_psi] at lower
  apply lower.antisymm
  by_cases deep : entry M 1 (d+s)+1 < entry M 1 (d+s+e)
  · cases jump : upg M (a+e) with
    | none => exact step.ordinary H hv h cur.bridge mid deep (by omega) f.size (by omega) bot sm jump
    | some k' =>
      obtain ⟨p',hp,_⟩ := upg_spec jump
      have lt := par_lt _ _ _ _ hp
      have := (sInvXJ_std H.std.1 H.std.2).1
      have := T0H10Core.par1_row_eq_succ this.r1s hp
      obtain ⟨b',hb,g⟩ := le1_par1_down right.guard (by omega)
      rw [hp] at hb
      cases hb
      have := (row_one g).le
      exact (prot e le_rfl old (anc_between active _ (by omega) (by omega)) step.bot
        _ _ jump hp lt).resolve_left (by
          intro bad
          have eq : p' = a := by omega
          subst p';omega)
  have ex : ExitPoint M (d+s) (d+s+m) (d+s+e) :=
    ⟨f.left,path,par_of_window H.std (by omega) left.guard (by omega),step.bot⟩
  obtain ⟨high,top⟩ := f.source.high _ f.left (by omega)
  have base := (ctx.window.same s ctx.within).2.2.trans rise.bottom
  have read := left_jump H.std hv f.size (by omega)
    (ex.jump H.std base high top (by omega) (path.trans (anc_between active _ (by omega) (by omega))))
  have other := ex.copy H.std gap.same old (by omega) gap.size.le
  have upper := other.upper H hv ht h hh (fun nn sm => ctx.prior nn (sm.trans_le run.rank))
    hr last.heart.bottom f.right (f.target.high _ other.child (by omega)).1 (by omega) small
  exact upper.trans_eq (cnt.stable.target.trans read.symm)

end ActivePath


namespace ActivePath


theorem AllRaised.pair_step (H : Data M p) (hv : Prior M)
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
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (pt : RisingCall M rk (d+s) (d+t+1) a u n z' q)
    (out : RisingOutput M rk (d+s) (d+t+1) a u n z' q)
    (pair : LivePair M (d+s) (d+t+1) a u z' q e) :
    ZeroNode M rk (d+s) (d+t+1) i a u m l e := by
  have := (mem_children pair.child).1
  have := (mem_children pt.child).1
  have := pt.old
  obtain ⟨hi,top⟩ := cur.all _ pt.child (by omega)
  obtain ⟨peer,mr,_⟩ := RisingCall.peer H.std cnt.frame pt cur
  have eq' := T0H10Core.par1_row_eq_succ (sInvXJ_std H.std.1 H.std.2).1.r1s pair.parent
  have step : StepAcross M (d+s) a z' e :=
    ⟨by omega,.pair pt.child pair.child pair.same,.pair peer (cl_mem_children pair.seen) (by omega),pair.bot⟩
  exact cur.toZeroNode.advance H hv ht h hh ctx rise eq last v hz gap slot cnt sharp step pair.old pair.path pair.rev
    (cur.toZeroNode.protect_pair H hv ht h hh ctx last gap cnt pt out hi top mr pair)

theorem ZeroNode.child_step (H : Data M p) (hv : Prior M)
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
    (ch : d+s+e ∈ children M (d+s+z')) (bot : entry M 2 (d+s+e) = 0)
    (old : e < u) (active : Anc0 M (d+s+e) (d+s+u))
    (rev : (valuation (M.take (d+t+1))).o (d+s+e) ≤ (valuation M).o (a+e)) :
    ZeroNode M rk (d+s) (d+t+1) i a u m l e := by
  have := (mem_children ch).1
  have peer := gap.same.child_inside H.std gap.size.le old ch
  have zero : ZeroChild M (a+z') (a+e) :=
    ⟨peer,cur.right.here,(e2_of_col (gap.same _ old)).trans bot⟩
  exact cur.advance H hv ht h hh ctx rise eq last v hz gap slot cnt sharp ⟨by omega,.child ch,.child peer,bot⟩ old active rev
    (cur.protectedPath.extend gap (by omega) (anc0_of_child ch)
      (fun _ _ _ sub hl jump hp lt => zero_before H.std zero sub hl jump hp lt))

end ActivePath

#print axioms ActivePath.AllRaised.pair_step
#print axioms ActivePath.ZeroNode.child_step
#print axioms ActivePath.ZeroNode.advance
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
