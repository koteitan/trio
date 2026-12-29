import Inverse.VaultReturnFlatCompare

/-! # A comparison can stop or follow a non-rising child at any depth -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

theorem CountedSpan.flat_no_follow (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (pt : LevelPoint M rk (d+s) a u m z')
    (lf : FlatPair M (d+s) (d+t+1) a (r+1) u z' w')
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
  obtain ⟨j',leaf,bot,ch,mem,late,bound⟩ := (lf.next H.std hv tail nil tie).resolve_left off
  obtain ⟨b,gd,low,gt⟩ := cnt.next_guard H hv ht h hh ctx rise eq last v gap slot pt leaf bot ch ((child_mid H.std lf.left.child leaf (by have := lf.old;omega)).trans (lf.left.low))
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

theorem CountedSpan.flat_continue (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (pt : LevelPoint M rk (d+s) a u m z')
    (lf : FlatPair M (d+s) (d+t+1) a (r+1) u z' w')
    (tail : LevelTail M (d+s) (d+t+1) a u z' w' D' F')
    (change : Anc0 M (d+s+z') (d+s+u) ∨ (valuation (M.take (a+u))).o (a+z') < (valuation M).o (a+z')) :
    Anc0 M (d+s+w') (d+s+u) ∨ (valuation (M.take (a+u))).o (a+w') < (valuation M).o (a+w') := by
  by_cases active : Anc0 M (d+s+w') (d+s+u)
  · exact .inl active
  right
  apply (tail.low.trans tail.high).lt_of_ne
  intro same
  have tie := tail.high.antisymm (same.symm.trans_le tail.low)
  have nil := (cnt.flat_no_follow H hv ht h hh ctx rise eq last v gap slot pt lf tail active tie).2
  rcases change with path|gain
  · exact active (lf.continue_left H.std tail path tie nil)
  exact tail.change gain same nil



theorem LevelTrack.stop_general (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)

    (pt : LevelTrack M rk (d+s) (d+t+1) a u m z')
    (upper : (valuation M).v (a+z') ≤ (valuation (M.take (d+t+1))).v (d+s+m))
    (stop : u = z'+1) : LevelEnd M rk (d+s) (d+t+1) i a u m z' := by
  subst u
  have f := cnt.frame
  have path := last.path.move last.toVisit
  have hr := path.rank.trans_lt ctx.small
  have sm := pt.smaller.trans hr
  have rank := pt.smaller.trans_le path.rank
  have prev : Before M p rk (rk true (a+z')) := fun nn lt => ctx.prior nn (lt.trans rank)
  have zero := (ctx.window.same s ctx.within).2.2.trans rise.bottom
  have deep := pt.next_path H hv h hh hr v.finish.toFit last.heart.bottom f rfl
  have sub := (pt.equal_sub H hv h hh hr zero f deep upper).2
  have := f.len
  have := f.size
  have := gap.size
  have st := Sibling.take (i:=d+t+1) H.std
  have cons := consistent st.1 st.2
  have good := (hv _ f.size).1.1
  have xl : d+s+z' < (M.take (d+t+1)).length := by rw [List.length_take];omega
  have ll := o_cl_eq cons good xl
  have rr := (output h hh (by omega : a+z' < M.length) sm).1
  have le := pt.high
  rw [ll,rr,sub] at le
  have eq' : t2B ((valuation (M.take (d+t+1))).v (d+s+z')) (valuation (M.take (d+t+1)))
      (CL (M.take (d+t+1)) (d+s+z')) ≤ t2B ((valuation M).v (a+z')) (valuation M) (CL M (a+z')) := by
    rw [sub]
    exact le_of_not_gt (fun gt => le.not_gt (psi_lt_psi_z_iff.mpr (.inr ⟨rfl,gt⟩)))
  have active (on : Anc0 M (d+s+z') (d+s+z'+1)) :
      d+s+z'+1 ∈ CL (M.take (d+t+1)) (d+s+z') :=
    child_of_grand st (by rw [entry_take M 2 (by omega),pt.zero])
      (anc0_to_take on (by omega)) (by rw [List.length_take];omega)
  have out : ¬ Anc0 M (a+z') (a+z'+1) := by
    intro on
    have right := child_of_grand H.std pt.bot on (by omega)
    have here := high_ancestor gap pt.old on
    have first := active here
    have fl : InnerFloor M (d+s) (d+t+1) a z' :=
      ⟨first,right,(counted_floor cons good first).trans eq',sub,f.size⟩
    have child := cl_mem_children (child_of_grand H.std pt.zero here (by omega))
    by_cases low : entry M 1 (d+s+z'+1) ≤ entry M 1 (d+s+z')
    case neg =>
      apply fl.no_rise H hv h hh prev sm pt.bot (lt_of_not_ge low)
      have X := (sInvXJ_std H.std.1 H.std.2).1
      have := X.r0p _ _ (mem_children_iff.mp child).2
      have := X.r0p _ _ (mem_children_iff.mp (cl_mem_children right)).2
      have := X.r1s _ _ (mem_children_iff.mp child).2
      have := gap.same.depth pt.old
      have := gap.same.base gap.pos (by omega)
      have := T0H10Core.par1_row_eq_succ X.r1s pt.parent
      have := T0H10Core.par1_row_eq_succ X.r1s (pt.toLevelPoint.parent_right H.std f)
      have dr := gap.drop
      rw [entry_col M (a+(z'+1))] at dr
      simp only [heartCol,TRIO.collt,← Nat.add_assoc] at dr
      split at dr <;> omega
    obtain ⟨b,gd,mid,lt⟩ := cnt.next_guard H hv ht h hh ctx rise eq last v gap slot
      pt.toLevelPoint child (flat_zero H.std pt.zero low child) (cl_mem_children right) low
    have := (row_one gd).le
    have := par_lt _ _ _ _ pt.parent
    exact lt.not_ge (fl.low H hv h hh prev sm
      (le1_par1_up gd (pt.toLevelPoint.parent_right H.std f) (by omega)) (by omega) mid)
  rw [children_nil_next out] at eq' le
  refine ⟨?_,pt.high.antisymm ?_,fun off => (off deep).elim⟩
  · intro on
    have gt := (z_lt_psi _ _ _).trans_le ((counted_floor cons good (active on)).trans eq')
    exact lt_irrefl z gt
  rw [ll,rr,sub,children_nil_next out]
  exact psi_le_psi_arg (z_le _)

theorem LevelTail.advance_flat (H : Data M p) (h : Ready M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (slot : OldSlot M x b i k a u m E)
    (pt : LevelTrack M rk x b a u m z')
    (lf : FlatPair M x b a r u z' l) (y : LevelTail M x b a u z' l D F)
    (change : Anc0 M (x+l) (x+u) ∨ (valuation (M.take (a+u))).o (a+l) < (valuation M).o (a+l)) :
    LowSpan M rk x b a u l ∨
    (z' < l ∧ LevelTrack M rk x b a u m l) := by
  have := f.len
  have := f.size
  have al := f.gap.size
  obtain ⟨A,ea,er,_,ef⟩ := y.old
  have lc := lf.left.child
  have rc := lf.right.child
  have lz := lf.left.zero H.std lc le_rfl
  have rz := lf.right.zero H.std rc le_rfl
  have rl : a+l < a+u := by have := lf.old;omega
  have := (mem_children lc).1
  have mem : a+l ∈ CL M (a+z') := by simp [ef]
  have sm := (rank_at_child h mem).trans pt.smaller
  have suf := lf.suffixPath H.std y pt.suffixPath
  have path := pt.path.trans (anc0_of_child lc)
  have := path.le
  have right := (f.gap.same.ancestor (by omega) (by omega : m ≤ l)
    (f.gap.same.depth (by omega))).mp path
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := T0H10Core.par1_row_eq_succ X.r1s pt.parent
  have := f.gap.same.base f.gap.pos (by omega)
  have := lf.left.low
  by_cases lo : entry M 1 (x+l) ≤ entry M 1 x
  · left
    refine ⟨by omega,by omega,suf _ (by omega) (by omega) ?_,lo,rz,sm,change,y.high⟩
    have mid := f.gap.same.middle (by omega : l < u)
    apply last_path H.std al f.target (cl_mem_children f.right) rl right
      (by split at mid <;> omega) suf
    obtain ⟨R,e⟩ := slot.right
    have ord := cl_sorted (M.take (a+u)) a
    rw [e] at ord ⊢
    intro j hj
    rcases List.mem_append.mp hj with hm|hm
    · exact ((List.pairwise_append.mp ord).2.2 _ hm _ List.mem_cons_self).le
    rw [List.mem_singleton.mp hm]
  have hp := par1_same_of_eq (mem_children lc).2 (mem_children_iff.mp lc).2 (by omega) pt.parent
  have next : LevelPoint M rk x a u m l := ⟨path,hp,by omega,sm⟩
  exact .inr ⟨by omega,⟨next,lz,rz,suf,y.low,y.high,change⟩⟩


#print axioms LevelTrack.stop_general
#print axioms CountedSpan.flat_continue
#print axioms LevelTail.advance_flat
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
