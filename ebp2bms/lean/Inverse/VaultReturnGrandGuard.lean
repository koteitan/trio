import Inverse.VaultReturnDirectWin

/-! # A strict bound on every right guard when a bottom-zero grandchild is exposed -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

theorem CountedSpan.grand_guard (H : Data M p) (hv : Prior M)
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
    (leaf : d+s+u ∈ children M (d+s+q)) (bot : entry M 2 (d+s+u) = 0)
    (ch : a+u ∈ children M (a+q)) :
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
  have := gap.same.depth inside
  have := gap.same.base gap.pos (by omega)
  have := anc0_e0_lt (row_one gd) (by omega)
  have dr := gap.drop
  rw [entry_col M (a+u),heartCol] at dr
  simp only [TRIO.collt] at dr
  have := X.r0p _ _ (mem_children_iff.mp child).2
  have above := (anc0_of_child child).trans (anc0_of_child leaf)
  have mid := X.loc.2.1 _ _ top leaf
  have := X.r1s _ _ (mem_children_iff.mp child).2
  have parent (e) (hp : par M 1 (d+s+u) = some e) : TRIO.le1 M e (d+s+z') :=
    guard_below child (guard_below leaf
      (le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans (mem_children leaf).2)) hp
        (mem_children leaf).2) (par_lt _ _ _ _ hp).ne)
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






set_option maxHeartbeats 900000 in
theorem AllRaised.first_zero (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (cur : AllRaised M rk (d+s) (d+t+1) i a u m l z')
    (child : d+s+q ∈ children M (d+s+z')) (inside : q < u)
    (leaf : d+s+u ∈ children M (d+s+q)) (bot : entry M 2 (d+s+u) = 0)
    (mem : a+q ∈ CL M (a+z')) (empty : CL (M.take (a+u)) (a+q) = [])
    (le : (valuation M).v (a+q) ≤ (valuation (M.take (d+t+1))).v (d+s+q)) :
    (valuation M).o (a+q) < (valuation (M.take (d+t+1))).o (d+s+q) := by
  have f := cnt.frame
  have := f.len
  have := f.size
  have := gap.size
  have rank := (rank_at_child h mem).trans (cur.smaller.trans_le (last.path.move last.toVisit).rank)
  have sm := rank.trans ctx.small
  have st := Sibling.take (i:=d+t+1) H.std
  have good := (hv _ f.size).1.1
  have cons := consistent st.1 st.2
  have hl : d+s+q < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have al : a+q < M.length := by omega
  have floor := counted_floor cons good (zero_take leaf bot f.len)
  rw [(output h hh al sm).1,o_cl_eq cons good hl]
  apply psi_lt_psi_z_iff.mpr
  rcases le.lt_or_eq with lt|idx
  · exact .inl lt
  refine .inr ⟨idx,lt_of_lt_of_le ?_ floor⟩
  unfold t2B
  change _ < step ((valuation M).v (a+q)) z ((valuation (M.take (d+t+1))).v (d+s+u)) z z
  apply smaller (isOT_psi_zz (good.ot_v _ (by rw [List.length_take];omega)))
    _ (List.forall_mem_map.mpr (output h hh al sm).2)
  intro w' e he
  obtain ⟨k',hk,e'⟩ := List.mem_map.mp he
  have path := growing_list H.std hv (by omega : a+q < a+u) gap.size
    (by rw [empty];exact List.ne_nil_of_mem hk)
  have right := direct_peer H.std gap inside leaf path
  have late : a+u ≤ k' := by
    by_contra! lt
    have bad := cl_earlier right hk lt
    rw [empty] at bad;contradiction
  have top := (cur.all _ child (by omega)).2
  obtain ⟨b,g,lo,mid,big⟩ := cnt.grand_guard H hv ht h hh ctx rise eq last v gap slot
    cur.target cur.path child inside top leaf bot right
  have peer := cl_mem_children mem
  have hi := row_two H.std mem (by rw [e2_of_col (gap.same _ inside),top];decide)
  have gd := le1_par1_up g (par1_of_child (mem_children_iff.mp peer).2 hi) al
  have := (mem_children peer).1
  have small := strict_guard h gd (by omega) ((h.rank _ al).1.trans sm)
  have sub := cl_mem_children hk
  have kl := (mem_children sub).2
  have rk' := rank_at_child h hk
  have lower := (child_mid H.std right sub late).trans mid
  have bound := child_ceiling H h hh (fun nn l => ctx.prior nn (l.trans rank)) gd sub
    ((h.rank _ kl).1.trans rk') sm (lower.trans_lt ((guard_mid_le g).trans_lt hi)) lower
  have ev := (output h hh kl (rk'.trans sm)).1
  rw [e'] at ev
  have below := (psi.inj ev).1.trans_le bound
  exact ⟨psi_lt_psi_z_iff.mpr (.inl (below.trans_lt big)),
    fun _ ge => ((below.trans_lt small).not_ge ge).elim⟩

#print axioms AllRaised.first_zero
#print axioms CountedSpan.grand_guard
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
