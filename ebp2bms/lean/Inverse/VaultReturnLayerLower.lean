import Inverse.VaultReturnLayerStart

/-! # Lower and direct steps in a layered comparison -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {A D F : List Nat} {l z' e : Nat}
namespace Layered
open ActivePath (StepAcross Protected)
theorem extend (prev : Protected M x b a u z')
    (gap : Layer M x a u) (late : z' < e) (link : Anc0 M (x+z') (x+e))
    (before : ∀ j k p, Anc0 M (a+e) j → j < M.length → upg M j = some k →
      par M 1 j = some p → p < a+e → p < a+z') :
    Protected M x b a u e := by
  intro v lo old path bot k p jump hp lt
  have := gap.size
  have sub := (gap.anc old lo).mp
    (anc_between path _ (by omega) (by omega))
  exact prev v (by omega) old (link.trans path) bot k p jump hp (before _ _ _ sub (by omega) jump hp lt)


theorem child (hs : standard M) (gap : Layer M x a u) (old : e < u)
    (ch : x+e ∈ children M (x+z')) : a+e ∈ children M (a+z') := by
  have := (mem_children ch).1
  have link := (gap.slice (s:=z') (u:=u-z') (by omega)).child_iff hs
    (by omega : e-z' < u-z')
  rw [show x+z'+(e-z')=x+e by omega, show a+z'+(e-z')=a+e by omega] at link
  exact link.mp ch

theorem Core.child_step (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (ch : x+e ∈ children M (x+z')) (bot : entry M 2 (x+e) = 0)
    (old : e < u) (active : Anc0 M (x+e) (x+u))
    (rev : (valuation (M.take b)).o (x+e) ≤ (valuation M).o (a+e)) :
    ActivePath.ZeroNode M rk x b i a u m l e := by
  have := (mem_children ch).1
  have f := c.frame
  have peer := child H.std f.gap.toLayer old ch
  have zero : ZeroChild M (a+z') (a+e) :=
    ⟨peer,cur.right.here,(f.gap.bot _ old).trans bot⟩
  exact c.advance H hv ht h hh cur ⟨by omega,.child ch,.child peer,bot⟩ old active rev
    (extend cur.protectedPath c.frame.gap.toLayer (by omega) (anc0_of_child ch)
      (fun _ _ _ sub hl jump hp lt => ActivePath.zero_before H.std zero sub hl jump hp lt))


theorem Core.lower_active (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (choice : LowerChoice M x b x a u z' e) :
    Anc0 M (x+e) (x+u) := by
  by_contra off
  have f := c.frame
  have := f.before
  have := f.len
  have := f.size
  have := (mem_children f.left).1
  have := f.gap.room
  have := cur.path.le
  have := choice.late
  have old := choice.old
  have path := cur.path.trans choice.left.path
  have bot := (f.gap.bot e old).trans choice.bot
  have peer := (f.gap.anc old (by omega : m ≤ e)).mp path
  have small := bottom_rank H.std hv h.rank f.right peer (by omega) bot
  have start : PastNode M x u m e := by
    refine ⟨path,old,off,?_⟩
    intro j _ eq'
    have top : entry (M.take (x+u)) 2 (x+e) = 1 := e2_of_col eq'
    rw [entry_take M 2 (by omega),choice.bot] at top;contradiction
  have bound := c.bound
  have low := (bound _ path (by omega) start.nb).1.upper
  rw [show x+e+(a-x)=a+e by omega] at low
  have gt := choice.motion.resolve_left off
  have suf := choice.suffix (low.trans_lt gt)
  have hr := c.small
  obtain ⟨q,past,zero,lt,rank,end'⟩ := PastNode.seek H hv h hh f bound start hr le_rfl (by
    intro k lo old _ ha
    exact off (((f.gap.anc old lo).mpr
      (suf _ (by omega) (by omega))).trans ha)) (mode:=true) gt small
  have := past.old
  have := past.path.le
  have on := cur.path.trans cur.active
  have end' := end'.resolve_right (fun neg => neg (anc_between on _ (by omega) (by omega)))
  have anc := suf (a+q) (by omega) (by omega)
  have no : ¬ Anc0 M (a+e) (a+q+1) := by
    intro ha
    apply off
    apply f.gap.pull old
    rwa [end']
  apply c.terminal H hv ht h hh past zero lt rank end'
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
  have before := ActivePath.before_lower choice.right anc (by omega) hp (ActivePath.earlier_parent anc lim jump hp)
  have sub := cur.active
  rw [end'] at sub
  exact (cur.protectedPath q (by omega) past.old sub zero _ _ jump hp before).resolve_right
    (fun le => le.not_gt lt)


theorem Core.lower_step (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (choice : LowerChoice M x b x a u z' e) :
    ActivePath.ZeroNode M rk x b i a u m l e := by
  exact c.advance H hv ht h hh cur
    ⟨choice.late,.lower choice.left,.lower choice.right,choice.bot⟩ choice.old
    (c.lower_active H hv ht h hh cur choice) choice.rev
    (extend cur.protectedPath c.frame.gap.toLayer choice.late choice.left.path
      (fun _ _ _ path hl _ hp lt => ActivePath.before_lower choice.right path hl hp lt))


theorem Core.low_bound (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (stop : ∀ e, z' < e → ¬ ActivePath.ZeroNode M rk x b i a u m l e) :
    LowBound M (x+z') b (a+z') (u-z') := by
  intro q pos len left bot suf
  have := cur.old
  have f := c.frame
  rw [Nat.add_assoc x z' q] at left bot
  rw [Nat.add_assoc,show a+z'+(u-z')=a+u by omega] at suf
  have old : z'+q < u := by omega
  have right := (f.gap.toLayer.lower old
    (show z' ≤ z'+q by omega)).mp left
  have source := left
  rw [Nat.add_assoc x z' q,Nat.add_assoc a z' q,show x+z'+(u-z')=x+u by omega]
  have no : ¬ LowerChoice M x b x a u z' (z'+q) :=
    fun choice => stop _ choice.late
      (c.lower_step H hv ht h hh cur choice)
  have rest : ∀ j, a+(z'+q) ≤ j → j < a+u → Anc0 M (a+(z'+q)) j :=
    fun j l h => anc_between suf _ l (by omega)
  exact ⟨le_of_not_gt fun lt => no ⟨by omega,old,left,right,source,bot,lt.le,.inr lt,fun _ => rest⟩,
    fun on => lt_of_not_ge fun le => no ⟨by omega,old,left,right,source,bot,le,.inl on,fun _ => rest⟩⟩


end Layered


namespace Layered
open ActivePath (StepAcross Protected)

theorem peer (hs : standard M) (f : StableFrame M x b a r u m)
    (pt : RisingCall M rk x b a u n z' q)
    (cur : ActivePath.AllRaised M rk x b i a u m l z') :
    a+q ∈ children M (a+z') ∧ entry M 1 (a+q) = entry M 1 (a+z')+1 ∧
    entry M 2 (a+q) = 1 := by
  obtain ⟨hi,top⟩ := cur.all _ pt.child (Nat.add_lt_add_left pt.old _)
  have guard := guard_child pt.child (le1_self ((mem_children pt.child).1.trans (mem_children pt.child).2)) (by omega)
  have := f.gap.along _ _ pt.old guard
  exact ⟨child hs f.gap.toLayer pt.old pt.child,by omega,(f.gap.bot _ pt.old).trans top⟩

theorem Core.protect_pair (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (pt : RisingCall M rk x b a u n z' q)
    (out : RisingOutput M rk x b a u n z' q)
    (hi : entry M 1 (x+q) = entry M 1 (x+z')+1)
    (top : entry M 2 (x+q) = 1)
    (mr : entry M 1 (a+q) = entry M 1 (a+z')+1)
    (pair : LivePair M x b a u z' q e) :
    Protected M x b a u e := by
  intro v' lo old path bot k' p' jump hp lt
  have f := c.frame
  have := f.len
  have := f.size
  have := f.gap.room
  have := (mem_children pt.child).1
  have := (mem_children pair.child).1
  have left := (anc0_of_child pair.child).trans path
  have right := (f.gap.anc old (by omega : q ≤ v')).mp
    (anc_between left _ (by omega) (by omega))
  have peer := cl_mem_children out.seen
  have er := cl_mem_children pair.seen
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have ne : p' ≠ a+q := by
    rintro rfl
    exact par1_e2_ne_one X.loc.2.1 hp ((f.gap.bot _ pt.old).trans top)
  have past := ActivePath.prior_guard ((f.gap.anc old lo).mp
    (anc_between path _ (by omega) (by omega))) (by omega) hp lt
  have le := (row_one (guard_below peer (guard_below er past lt.ne) ne)).le
  rcases le.lt_or_eq with sm|rfl
  · exact cur.protectedPath _ (by omega) old ((anc0_of_child pt.child).trans left) bot _ _ jump hp sm
  right
  have ex : ExitPoint M (x+z') (x+q) (x+v') := ⟨pt.child,
    anc_between left _ (by omega) (by omega),(f.gap.toLayer.parent_iff H.std old).mpr hp,bot⟩
  have read := left_jump H.std hv f.size (by omega)
    (ex.jump H.std cur.left.here hi top (by omega) left)
  have zero := (f.gap.bot _ old).trans bot
  have other : ExitPoint M (a+z') (a+q) (a+v') := ⟨peer,right,hp,zero⟩
  have prev := cur.smaller
  have upper := other.upper H hv ht h hh (fun nn sm => c.prior nn (sm.trans prev))
    (prev.trans c.small) cur.right.here out.seen mr (by omega)
    (bottom_rank H.std hv h.rank out.seen right (by omega) zero)
  exact upper.trans_eq (out.same.symm.trans read.symm)



theorem Core.pair_step (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.AllRaised M rk x b i a u m l z')
    (pt : RisingCall M rk x b a u n z' q)
    (out : RisingOutput M rk x b a u n z' q)
    (pair : LivePair M x b a u z' q e) :
    ActivePath.ZeroNode M rk x b i a u m l e := by
  have := (mem_children pair.child).1
  have := (mem_children pt.child).1
  have := pt.old
  obtain ⟨hi,top⟩ := cur.all _ pt.child (by omega)
  obtain ⟨peer,mr,_⟩ := peer H.std c.frame pt cur
  have eq' := T0H10Core.par1_row_eq_succ (sInvXJ_std H.std.1 H.std.2).1.r1s pair.parent
  have step : StepAcross M x a z' e :=
    ⟨by omega,.pair pt.child pair.child pair.same,.pair peer (cl_mem_children pair.seen) (by omega),pair.bot⟩
  exact c.advance H hv ht h hh cur.toZeroNode step pair.old pair.path pair.rev
    (c.protect_pair H hv ht h hh cur.toZeroNode pt out hi top mr pair)


end Layered

#print axioms Layered.Core.pair_step
#print axioms Layered.Core.low_bound
#print axioms Layered.Core.child_step
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
