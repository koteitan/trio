import Inverse.VaultReturnLiveAdvance

/-! # A lower child carrying the comparison must itself contain the difference -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


variable {e : Nat}
namespace ActivePath


theorem ZeroNode.lower_active (H : Data M p) (hv : Prior M)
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
    (choice : LowerChoice M (d+s) (d+t+1) i a u z' e) :
    Anc0 M (d+s+e) (d+s+u) := by
  by_contra off
  have f := cnt.frame
  have := f.before
  have := f.len
  have := f.size
  have := slot.pos
  have := gap.size
  have := cur.path.le
  have := choice.late
  have old := choice.old
  have path := cur.path.trans choice.left.path
  have bot := (e2_of_col (gap.same e old)).trans choice.bot
  have peer := (gap.same.ancestor old.le (by omega : m ≤ e) (gap.same.depth old)).mp path
  have small := bottom_rank H.std hv h.rank slot.second peer (by omega) bot
  have start : PastNode M (d+s) u m e := by
    refine ⟨path,old,off,?_⟩
    intro j _ eq'
    have top : entry (M.take (d+s+u)) 2 (d+s+e) = 1 := e2_of_col eq'
    rw [entry_take M 2 (by omega),choice.bot] at top;contradiction
  have bound := cnt.bounds H hv ht h hh ctx rise eq last v gap slot
  have low := (bound _ path (by omega) start.nb).1.upper
  rw [show d+s+e+(a-(d+s))=a+e by omega] at low
  have gt := choice.motion.resolve_left off
  have suf := choice.suffix (low.trans_lt gt)
  have hr := (last.path.move last.toVisit).rank.trans_lt ctx.small
  obtain ⟨q,past,zero,lt,rank,end'⟩ := start.seek H hv h hh f bound hr le_rfl (by
    intro k lo old _ ha
    exact off (((gap.same.ancestor old.le lo (gap.same.depth old)).mpr
      (suf _ (by omega) (by omega))).trans ha)) (mode:=true) gt small
  have := past.old
  have := past.path.le
  have on := cur.path.trans cur.active
  have end' := end'.resolve_right (fun neg => neg (anc_between on _ (by omega) (by omega)))
  have anc := suf (a+q) (by omega) (by omega)
  have no : ¬ Anc0 M (a+e) (a+q+1) := by
    intro ha
    apply off
    apply high_ancestor gap old
    rwa [end']
  apply past.terminal H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on zero lt rank end'
  intro w p' jump hp
  have dep : entry M 0 (a+q+1) ≤ entry M 0 (a+e) := by
    by_contra! large
    apply no
    apply path_of_depth (by omega)
    intro t lo hi
    rcases hi.eq_or_lt with rfl|lt
    · exact large
    exact anc0_interval anc _ lo (by omega)
  have lim : entry M 0 w ≤ entry M 0 (a+e) := by
    by_cases eq : w = a+q+1
    · rwa [eq]
    exact (upg_climb_e0 jump eq).le.trans dep
  have before := before_lower choice.right anc (by omega) hp (earlier_parent anc lim jump hp)
  have sub := cur.active
  rw [end'] at sub
  exact (cur.protectedPath q (by omega) past.old sub zero _ _ jump hp before).resolve_right
    (fun le => le.not_gt lt)

theorem ZeroNode.lower_step (H : Data M p) (hv : Prior M)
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
    (choice : LowerChoice M (d+s) (d+t+1) i a u z' e) :
    ZeroNode M rk (d+s) (d+t+1) i a u m l e := by
  exact cur.advance H hv ht h hh ctx rise eq last v hz gap slot cnt sharp
    ⟨choice.late,.lower choice.left,.lower choice.right,choice.bot⟩ choice.old
    (cur.lower_active H hv ht h hh ctx rise eq last v hz gap slot cnt sharp choice) choice.rev
    (cur.protectedPath.extend gap choice.late choice.left.path
      (fun _ _ _ path hl _ hp lt => before_lower choice.right path hl hp lt))

end ActivePath


namespace ActivePath


theorem AllRaised.win (H : Data M p) (hv : Prior M)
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
    (stop : ∀ e, z' < e → ¬ ZeroNode M rk (d+s) (d+t+1) i a u m l e)
    (safe : PriorSafe M) :
    Outrun (kids (M.take (d+t+1)) (d+s+z')) (kids M (a+z')) := by
  have on := cur.path.trans cur.active
  have br : HighBranch M (d+s+z') (d+s+u) := by
    refine ⟨cur.active,?_⟩
    intro e ch le
    rcases le.lt_or_eq with lt|rfl
    · exact cur.all _ ch lt
    have top := cur.direct_high H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on safe ch
    have mid := (sInvXJ_std H.std.1 H.std.2).1.r1s _ _ (mem_children_iff.mp ch).2
    have gt := lt_of_not_ge (fun low => (by have := flat_zero H.std cur.left.here low ch;omega : False))
    exact ⟨by omega,top⟩
  have no : ∀ e, LowerChoice M (d+s) (d+t+1) i a u z' e → False :=
    fun e step => stop e step.late (cur.toZeroNode.lower_step H hv ht h hh ctx rise eq last v hz gap slot cnt sharp step)
  by_contra lose
  have deep := fun leaf => lose (cur.direct_win H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on br leaf)
  obtain ⟨q,pt⟩ := cur.active_call H hv ht h hh ctx rise eq last v gap slot cnt br deep lose
  rcases cur.split_call H hv ht h hh ctx rise eq last v gap slot cnt pt with index|out
  · obtain ⟨y,e,f⟩ := cur.choose_bump H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on pt index lose
    have := gap.size
    have := last.heart.before
    exact no _ (BumpChoice.lower_choice H.std hv cnt.frame v.start (by omega) cur pt f)
  obtain ⟨e,pair⟩ := RisingOutput.pair H hv ht h hh ctx rise eq last v hz gap slot cnt sharp on cur pt out no
  have := (mem_children pt.child).1
  have := (mem_children pair.child).1
  exact stop e (by omega) (cur.pair_step H hv ht h hh ctx rise eq last v hz gap slot cnt sharp pt out pair)

end ActivePath

#print axioms ActivePath.AllRaised.win
#print axioms ActivePath.ZeroNode.lower_step
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
