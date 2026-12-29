import Inverse.VaultReturnBumpWindow

/-! # The guard at the exposed edge of a nested bump -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

theorem CountedSpan.bump_guard (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (pt : ZeroBridge M (d+s) (d+t+1) a (d+s+z') (a+z'))
    (path : Anc0 M (d+s+m) (d+s+z'))
    (child : d+s+q ∈ children M (d+s+z')) (inside : q < u)
    (top : entry M 2 (d+s+q) = 1)
    (bump : d+s+w' ∈ children M (d+s+q)) (bb : entry M 2 (d+s+w') = 1)
    (old : w' < u)
    (leaf : d+s+u ∈ children M (d+s+w')) (bot : entry M 2 (d+s+u) = 0)
    (ch : a+u ∈ children M (a+w')) :
    ∃ b, TRIO.le1 M b (a+z') ∧ b ≤ a+z' ∧ entry M 1 (a+u) ≤ entry M 1 b ∧
      (valuation M).v b < (valuation (M.take (d+t+1))).v (d+s+u) := by
  have f := cnt.frame
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := slot.pos
  have := path.le
  have := f.before
  have := f.len
  have := f.size
  have := gap.size
  have := v.finish.depth
  have gd := pt.left.guard
  have := pt.offset
  have := pt.right.high
  have lt : a < a+z' := by omega
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := X.r0p _ _ (mem_children_iff.mp ch).2
  have := gap.same.depth old
  have := gap.same.base gap.pos (by omega)
  have := anc0_e0_lt (row_one gd) (by omega)
  have dr := gap.drop
  rw [entry_col M (a+u),heartCol] at dr
  simp only [TRIO.collt] at dr
  have := X.r0p _ _ (mem_children_iff.mp child).2
  have := X.r0p _ _ (mem_children_iff.mp bump).2
  have above := (anc0_of_child child).trans ((anc0_of_child bump).trans (anc0_of_child leaf))
  have mid := X.loc.2.1 _ _ bb leaf
  have := X.r1s _ _ (mem_children_iff.mp child).2
  have parent (e) (hp : par M 1 (d+s+u) = some e) : TRIO.le1 M e (d+s+z') :=
    guard_below child (guard_below bump (guard_below leaf
      (le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans (mem_children leaf).2)) hp
        (mem_children leaf).2) (par_lt _ _ _ _ hp).ne)
      (by rintro rfl;exact par1_e2_ne_one X.loc.2.1 hp bb))
      (by rintro rfl;exact par1_e2_ne_one X.loc.2.1 hp top)
  by_cases inner : entry M 1 (d+s)+1 < entry M 1 (d+s+u)
  · obtain ⟨q,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (d+s+u))
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have ll := (mem_children leaf).2
    have lq := par_lt _ _ _ _ hp
    have gq := parent _ hp
    obtain ⟨b,gb,eb,eqb⟩ := pt.copy q gq (by omega)
    have := (row_one gb).le
    rw [read_prefix H.std hv f.len lq f.size.le (.inl (by rw [par_take M 1 _ f.len,hp]))] at eqb
    exact ⟨b,gb,this,by split at dr <;> omega,
      eqb.symm.trans_lt (strict_ancestor H.std hv f.len f.size hp)⟩
  suffices ∃ b, TRIO.le1 M b a ∧ entry M 1 (a+u) ≤ entry M 1 b ∧
      (valuation M).v b < (valuation (M.take (d+t+1))).v (d+s+u) by
    obtain ⟨b,g,mid,gt⟩ := this
    exact ⟨b,guard_comp g pt.right.guard,(row_one g).le.trans lt.le,mid,gt⟩
  by_cases less : entry M 1 (a+u) < entry M 1 (d+s+u)
  · obtain ⟨q,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (d+s+u))
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have hq := anc0_of_par M 1 q (d+s+u) hp
    have qm := row_one (parent _ hp)
    have qx := earlier_of_guard gd qm (by omega)
    have big := strict_ancestor H.std hv f.len f.size hp
    have ll := (mem_children leaf).2
    have hw := (le1_window ll hq).mp
      (le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans ll)) hp ll)
    have src := (le1_window (by omega : d+s < M.length) qx).mpr
      (fun _ hq' h' ne => hw _ hq' (h'.trans ((row_one gd).trans above)) ne)
    obtain ⟨b,guard,mid,ev⟩ := f.guard _ src
    exact ⟨b,guard,by omega,ev.trans_lt big⟩
  have guard : TRIO.le1 M (d+s) (d+s+u) := by
    by_contra ng
    rw [if_neg ng] at dr
    omega
  have gt := (le1_window guard.2.1 (row_one guard)).mp guard _ (row_one guard) (.refl _) (by omega)
  have par := par_of_window H.std (mem_children leaf).2 guard (by omega)
  have ex : ExitPoint M (d+s) (d+s+m) (d+s+u) := ⟨f.left,path.trans above,par,bot⟩
  apply cnt.guard_at_exit H hv ht h hh ctx rise eq last v gap slot
    (depth:=entry M 0 (d+s+u)-entry M 0 (d+s)) (by omega) (by omega) ex (by omega)









open BumpAt

set_option maxHeartbeats 900000 in
theorem RisingCall.bound_tail (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (pt : RisingCall M rk (d+s) (d+t+1) a u n z' q)
    (index : RisingIndex M rk (d+s) (d+t+1) a u n z' q)
    (atB : Broad.BumpAt M p n rk (a+q))
    (e : Nat) (hc : e ∈ children (M.take (d+s+u)) (d+s+q))
    (leaf : d+s+u ∈ children M e)
    (k' : Nat) (hk : k' ∈ children M (e+(a-(d+s)))) (late : a+u ≤ k') :
    (valuation M).o k' < (valuation (M.take (d+t+1))).o (d+s+u) := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have := f.before
  have := pt.old
  have := (mem_children pt.child).1
  have top := (cur.all _ pt.child (by omega)).2
  obtain ⟨ch,mid,bot⟩ := pt.peer H.std f cur
  have := (mem_children hc).1
  have EL := (mem_children hc).2
  rw [List.length_take] at EL
  obtain ⟨w',rfl⟩ := Nat.exists_eq_add_of_le (by omega : d+s ≤ e)
  rw [show d+s+w'+(a-(d+s))=a+w' by omega] at hk
  have cap := empty_top (Sibling.take H.std) (by rw [entry_take M 2 (by omega),top]) index.empty
  have eqb := bump_of_topped (Sibling.take H.std) hc cap
  have hl : d+s+q < (M.take (d+s+u)).length := by rw [List.length_take];omega
  have eqr := f.link.bump _ (by omega) hl _ hc eqb
  rw [show d+s+q+(a-(d+s))=a+q by omega,show d+s+w'+(a-(d+s))=a+w' by omega,
      col_take M (by omega),bump_take M (by omega)] at eqr
  rw [col_take M (by omega),bump_take M (by omega)] at eqb
  rw [children_take,List.mem_filter] at hc
  have hr := gap.same.child_inside H.std gap.size.le (by omega : w' < u) hc.1
  have ha := anc_between (anc0_of_child hk) (a+u) (by omega) late
  have right := direct_peer H.std gap (by omega : w' < u) leaf ha
  obtain ⟨b,g,_,md,big⟩ := CountedSpan.bump_guard H hv ht h hh ctx rise eq last v gap slot cnt
    cur.target cur.path pt.child pt.old top hc.1 (e2_of_col eqb) (by omega) leaf
    (grand_zero H.std hc.1 eqb leaf) right
  have gr := le1_par1_up g (par1_of_child (mem_children_iff.mp ch).2 (by omega)) (mem_children ch).2
  have kl := (mem_children hk).2
  have rk' := atB.rank h ⟨hr,eqr⟩ hk
  have rank := (h.rank _ kl).1.trans rk'
  have km := (child_mid H.std right hk late).trans md
  have low := km.trans_lt ((guard_mid_le g).trans_lt (by omega : entry M 1 (a+z') < entry M 1 (a+q)))
  have bound : (valuation M).v k' ≤ (valuation M).v b := by
    apply ceiling H h hh atB.prior ((guard_rank h.rank gr).trans_lt atB.small)
      ((middle_ancestor gr).trans (anc0_of_child hr)) eqr hk rank atB.small low km
    intro w path ne le
    have := bump_e1 eqr
    have sub := anc0_par (anc0_par path ne (mem_children_iff.mp hk).2)
      (by intro e;subst w;omega) (mem_children_iff.mp hr).2
    exact earlier_of_guard gr sub (by omega)
  have st := Sibling.take (i:=d+t+1) H.std
  rw [(output h hh kl (rk'.trans atB.small)).1,
    o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 (by rw [List.length_take];omega :
      d+s+u < (M.take (d+t+1)).length)]
  exact psi_lt_psi_z_iff.mpr (.inl (bound.trans_lt big))

#print axioms RisingCall.bound_tail
#print axioms CountedSpan.bump_guard
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
