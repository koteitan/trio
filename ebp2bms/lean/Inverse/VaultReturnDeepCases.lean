import Inverse.VaultReturnInnerOrigin

/-! # The first child below the high grandchild must also match -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l : Nat}

set_option maxHeartbeats 1200000 in
theorem CountedSpan.deeper (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (high : entry M 1 (d+s+l) = entry M 1 (d+s)+1)
    (inner : GrandInner M (d+s) (d+t+1) a u m l) : l+1 < u := by
  have := inner.old
  by_contra! le
  obtain rfl : u = l+1 := by omega
  have f := cnt.frame
  have y := cnt.tail
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have fl := inner.floor H hv h hh hr f y high
  obtain ⟨lc,rc,_,mem⟩ := y.grands H.std f high
  have rk' := ((rank_at_child h mem).trans (rank_at_child h f.right)).trans_le path.rank
  have prev : Before M p rk (rk true (a+l)) := fun nn lt => ctx.prior nn (lt.trans rk')
  have sm := rk'.trans ctx.small
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have left := cl_mem_children inner.left
  have right := cl_mem_children inner.right
  have bot := rc.zero
  have dp := v.finish.depth
  have size := gap.size
  have := f.len
  have := f.size
  have := f.before
  have := (mem_children lc.child).1
  have := (mem_children lc.leaf).1
  have dep : entry M 0 (d+s+l+1) = entry M 0 (d+s)+3 := by
    rw [X.r0p _ _ (mem_children_iff.mp left).2,X.r0p _ _ (mem_children_iff.mp lc.leaf).2,
      X.r0p _ _ (mem_children_iff.mp lc.child).2]
  have dep' : entry M 0 (a+l+1) = entry M 0 a+3 := by
    rw [X.r0p _ _ (mem_children_iff.mp right).2,X.r0p _ _ (mem_children_iff.mp rc.leaf).2,
      X.r0p _ _ (mem_children_iff.mp rc.child).2]
  have := gap.same.base gap.pos (by omega)
  have := rc.mid
  have := rc.same
  have dr := gap.drop
  rw [entry_col M (a+(l+1)),heartCol] at dr
  simp only [TRIO.collt,← Nat.add_assoc] at dr
  have lo : entry M 1 (d+s+l+1) ≤ entry M 1 (d+s+l) := by
    by_contra! rise'
    have := X.r1s _ _ (mem_children_iff.mp left).2
    apply fl.no_rise H hv h hh prev sm bot rise'
    split at dr <;> omega
  have level : Level M (d+s+l) := ⟨lc.zero,fun _ hc =>
    (child_mid H.std left hc (mem_children hc).1).trans lo⟩
  have zero := level.child_zero H.std left
  suffices ∃ b, TRIO.le1 M b a ∧ entry M 1 (a+l+1) ≤ entry M 1 b ∧
      (valuation M).v b < (valuation (M.take (d+t+1))).v (d+s+l+1) by
    obtain ⟨b,gd,low,lt⟩ := this
    have := (row_one gd).le
    exact lt.not_ge (fl.low H hv h hh prev sm (le1_par1_up gd rc.par (mem_children rc.leaf).2)
      (by omega) low)
  by_cases low : entry M 1 (a+l+1) < entry M 1 (d+s+l+1)
  · obtain ⟨q,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (d+s+l+1))
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have hq := anc0_of_par M 1 q (d+s+l+1) hp
    have ql := anc0_par hq (par_lt _ _ _ _ hp).ne (mem_children_iff.mp left).2
    have qm := anc0_par ql (by intro e;subst q;omega) (mem_children_iff.mp lc.leaf).2
    have qx := anc0_par qm (by intro e;subst q;have := lc.mid;omega) (mem_children_iff.mp lc.child).2
    have big := strict_ancestor H.std hv (by omega : d+s+l+1 < d+t+1) f.size hp
    have ll := (mem_children left).2
    have hw := (le1_window ll hq).mp
      (le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans ll)) hp ll)
    have gd := (le1_window (by omega : d+s < M.length) qx).mpr
      (fun _ hq' h' ne => hw _ hq' (h'.trans ((anc0_of_child lc.child).trans
        ((anc0_of_child lc.leaf).trans (anc0_of_child left)))) ne)
    obtain ⟨b,guard,mid,ev⟩ := f.guard _ gd
    exact ⟨b,guard,by omega,ev.trans_lt big⟩
  have guard : TRIO.le1 M (d+s) (d+s+l+1) := by
    by_contra ng
    rw [if_neg (show ¬ TRIO.le1 M (d+s) (d+s+(l+1)) from ng)] at dr
    omega
  have gt := (le1_window guard.2.1 (row_one guard)).mp guard _ (row_one guard) (.refl _) (by omega)
  have par := par_of_window H.std (mem_children left).2 guard (by omega)
  have pt : ExitPoint M (d+s) (d+s+m) (d+s+(l+1)) :=
    ⟨lc.child,(anc0_of_child lc.leaf).trans (anc0_of_child left),par,zero⟩
  exact cnt.guard_at_exit H hv ht h hh ctx rise eq last v gap slot dep dep' pt (by rw [← Nat.add_assoc];omega)

def DeepCases := ∀ M p, Data M p → Prior M → Twins (M.take p) (valuation (M.take p)) →
  ∀ rk n, Ready M (valuation M) rk n → Earlier M (valuation M) rk n →
  ∀ d j t s, Broad.Stage M p n rk d j t s true → Broad.Sharp M rk (rk true (j+s)) →
  ∀ c, RaisedAt M d j t s c → entry M 2 c = 1 →
    (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s) →
  ∀ i k a L P w, LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w →
  ∀ r u, FinalReplay M (d+s) (j+s) (d+t+1) i a r u P →
    HeartGap M (d+s) a (r+1) u →
  ∀ m E, OldSlot M (d+s) (d+t+1) i k a u m E →
  ∀ l D F, CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F →
    entry M 1 (d+s+l) = entry M 1 (d+s)+1 →
    GrandInner M (d+s) (d+t+1) a u m l → l+1 < u → False



theorem complete_of_deep_cases (remaining : DeepCases) : Complete := by
  apply complete_of_inner_cases
  intro M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high inner
  exact remaining M p H hv ht rk n h hh d j t s ctx sharp c rise hz eq i k a L P w last r u v gap m E slot l D F cnt high
    inner (cnt.deeper H hv ht h hh ctx rise eq last v gap slot high inner)


#print axioms CountedSpan.deeper
#print axioms complete_of_deep_cases
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
