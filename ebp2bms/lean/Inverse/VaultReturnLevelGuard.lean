import Inverse.VaultReturnLevelNext

/-! # A direct child below any point with the original middle parent cannot catch up -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

structure LevelPoint (M : Mat) (rk : Bool → Nat → Nat) (x a u m z' : Nat) : Prop where
  path : Anc0 M (x+m) (x+z')
  parent : par M 1 (x+z') = some x
  old : z' < u
  smaller : rk true (a+z') < rk true a

set_option maxHeartbeats 850000 in
theorem CountedSpan.next_guard (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (pt : LevelPoint M rk (d+s) a u m z')
    (leaf : d+s+u ∈ children M (d+s+z')) (bot : entry M 2 (d+s+u) = 0)
    (ch : a+u ∈ children M (a+z')) (low : entry M 1 (d+s+u) ≤ entry M 1 (d+s+z')) :
    ∃ b, TRIO.le1 M b a ∧ entry M 1 (a+u) ≤ entry M 1 b ∧
      (valuation M).v b < (valuation (M.take (d+t+1))).v (d+s+u) := by
  have f := cnt.frame
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := pt.old
  have := f.before
  have := f.len
  have := f.size
  have := gap.size
  have := v.finish.depth
  have := T0H10Core.par1_row_eq_succ X.r1s pt.parent
  have gd := le1_par1_up (le1_self (by omega)) pt.parent (by omega)
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have := gap.same.depth pt.old
  have := gap.same.base gap.pos (by omega)
  have := anc0_e0_lt (row_one gd) (par_lt _ _ _ _ pt.parent).ne
  have dr := gap.drop
  rw [entry_col M (a+u),heartCol] at dr
  simp only [TRIO.collt] at dr
  by_cases less : entry M 1 (a+u) < entry M 1 (d+s+u)
  · obtain ⟨q,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (d+s+u))
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have hq := anc0_of_par M 1 q (d+s+u) hp
    have qm := anc0_par hq (par_lt _ _ _ _ hp).ne (mem_children_iff.mp leaf).2
    have qx := earlier_of_guard gd qm (by omega)
    have big := strict_ancestor H.std hv f.len f.size hp
    have ll := (mem_children leaf).2
    have hw := (le1_window ll hq).mp
      (le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans ll)) hp ll)
    have src := (le1_window (by omega : d+s < M.length) qx).mpr
      (fun _ hq' h' ne => hw _ hq' (h'.trans ((row_one gd).trans (anc0_of_child leaf))) ne)
    obtain ⟨b,guard,mid,ev⟩ := f.guard _ src
    exact ⟨b,guard,by omega,ev.trans_lt big⟩
  have guard : TRIO.le1 M (d+s) (d+s+u) := by
    by_contra ng
    rw [if_neg ng] at dr
    omega
  have gt := (le1_window guard.2.1 (row_one guard)).mp guard _ (row_one guard) (.refl _) (by omega)
  have par := par_of_window H.std (mem_children leaf).2 guard (by omega)
  have ex : ExitPoint M (d+s) (d+s+m) (d+s+u) := ⟨f.left,pt.path.trans (anc0_of_child leaf),par,bot⟩
  apply cnt.guard_at_exit H hv ht h hh ctx rise eq last v gap slot
    (depth:=entry M 0 (d+s+u)-entry M 0 (d+s)) (by omega) (by omega) ex (by omega)

theorem LevelPoint.parent_right (hs : standard M) (f : StableFrame M x b a r u m)
    (pt : LevelPoint M rk x a u m z') : par M 1 (a+z') = some a := by
  have := f.len
  have := f.size
  have := pt.old
  have := f.gap.size
  have gd := le1_par1_up (le1_self (by omega)) pt.parent (by omega)
  have := T0H10Core.par1_row_eq_succ (sInvXJ_std hs.1 hs.2).1.r1s pt.parent
  have := f.gap.same.base f.gap.pos (by omega)
  apply par_of_window hs (by omega) ((f.gap.same.guarded pt.old (by omega) (by omega)).mp gd)
  rw [f.gap.same.middle pt.old,if_pos gd];omega



variable {D' F' : List Nat} {w' : Nat}
theorem CountedSpan.no_follow (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (pt : LevelPoint M rk (d+s) a u m z')
    (lf : LevelFrame M (d+s) (d+t+1) a (r+1) u z')
    (tail : LevelTail M (d+s) (d+t+1) a u z' w' D' F')
    (off : ¬ Anc0 M (d+s+w') (d+s+u))
    (tie : (valuation (M.take (d+t+1))).o (d+s+w') = (valuation M).o (a+w')) :
    D' = [] ∧ F' = [] := by
  by_cases nil : F' = []
  · have no := tail.tail tie
    rw [nil,List.map_nil] at no
    cases D' with
    | nil => exact ⟨rfl,nil⟩
    | cons e D' => exact (no (.inl ⟨_,_,rfl⟩)).elim
  exfalso
  obtain ⟨j',leaf,bot,ch,mem,late,bound⟩ := (tail.next H.std hv lf nil tie).resolve_left off
  obtain ⟨b,gd,low,gt⟩ := cnt.next_guard H hv ht h hh ctx rise eq last v gap slot pt leaf bot ch (lf.left.2 _ leaf)
  have := pt.old
  have := v.len
  have := lf.size
  have := gap.size
  have path := last.path.move last.toVisit
  have rank := pt.smaller.trans_le path.rank
  have sm := rank.trans ctx.small
  have hp := pt.parent_right H.std cnt.frame
  have sub := le1_par1_up gd hp (by omega)
  have child := cl_mem_children mem
  have kl := (mem_children child).2
  have rk' := rank_at_child h mem
  have le := (child_mid H.std ch child late).trans low
  have ba : entry M 1 b ≤ entry M 1 a := by
    by_cases e : b = a
    · rw [e]
    exact ((le1_window gd.2.1 (row_one gd)).mp gd a (row_one gd) (.refl _) (Ne.symm e)).le
  have := par1_entry_lt hp
  have upper := child_ceiling H h hh (fun nn lt => ctx.prior nn (lt.trans rank)) sub child
    ((h.rank _ kl).1.trans rk') sm (by omega) le
  have st' := Sibling.take (i:=d+t+1) H.std
  apply bound.not_gt
  rw [(output h hh kl (rk'.trans sm)).1,
    o_cl_eq (consistent st'.1 st'.2) (hv _ lf.size).1.1
      (by rw [List.length_take];omega : d+s+u < (M.take (d+t+1)).length)]
  exact psi_lt_psi_z_iff.mpr (.inl (upper.trans_lt gt))

theorem CountedSpan.continue_at (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (pt : LevelPoint M rk (d+s) a u m z')
    (lf : LevelFrame M (d+s) (d+t+1) a (r+1) u z')
    (tail : LevelTail M (d+s) (d+t+1) a u z' w' D' F')
    (change : Anc0 M (d+s+z') (d+s+u) ∨ (valuation (M.take (a+u))).o (a+z') < (valuation M).o (a+z')) :
    Anc0 M (d+s+w') (d+s+u) ∨ (valuation (M.take (a+u))).o (a+w') < (valuation M).o (a+w') := by
  by_cases active : Anc0 M (d+s+w') (d+s+u)
  · exact .inl active
  right
  apply (tail.low.trans tail.high).lt_of_ne
  intro same
  have tie := tail.high.antisymm (same.symm.trans_le tail.low)
  have nil := (cnt.no_follow H hv ht h hh ctx rise eq last v gap slot pt lf tail active tie).2
  rcases change with path|gain
  · exact active (tail.continue_left H.std lf path tie nil)
  exact tail.change gain same nil

#print axioms CountedSpan.no_follow
#print axioms CountedSpan.continue_at
#print axioms CountedSpan.next_guard
#print axioms LevelPoint.parent_right
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
