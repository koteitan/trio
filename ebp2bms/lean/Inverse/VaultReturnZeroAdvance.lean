import Inverse.VaultReturnZeroStop

/-! # Continue through the final matched bottom-zero child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem CountedSpan.zero_path_no_follow (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)

    (pt : ZeroTrack M rk (d+s) (d+t+1) i a u m z')
    (bridge : ZeroBridge M (d+s) (d+t+1) a (d+s+z') (a+z'))
    (lf : ZeroPair M (d+s) (d+t+1) a (r+1) u z' w')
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
  have := pt.old
  have := v.len
  have := lf.size
  have := gap.size
  have path := last.path.move last.toVisit
  have rank := pt.smaller.trans_le path.rank
  have sm := rank.trans ctx.small
  have prior : Before M p rk (rk true (a+z')) := fun nn lt => ctx.prior nn (lt.trans rank)
  have child := cl_mem_children mem
  have kl := (mem_children child).2
  have rk' := rank_at_child h mem
  have small := (h.rank _ kl).1.trans rk'
  have upper : (valuation M).v j' < (valuation (M.take (d+t+1))).v (d+s+u) := by
    by_cases low : entry M 1 (d+s+u) ≤ entry M 1 (d+s+z')
    · obtain ⟨b,gd,lt,mid,gt⟩ := cnt.zero_path_guard H hv ht h hh ctx rise eq last v gap slot
        bridge pt.old pt.path leaf bot ch low
      have := (le1_window gd.2.1 (row_one gd)).mp gd _ (row_one gd) (.refl _) lt.ne'
      exact (child_ceiling H h hh prior gd child small sm
        ((child_mid H.std ch child late).trans_lt (mid.trans_lt this))
        ((child_mid H.std ch child late).trans mid)).trans_lt gt
    have big := strict_ancestor H.std hv v.len lf.size
      (par1_of_child (mem_children_iff.mp leaf).2 (lt_of_not_ge low))
    rw [← read_prefix H.std hv v.len (mem_children leaf).1 lf.size.le (.inl
      (by rw [par_take M 1 _ v.len];exact par1_of_child (mem_children_iff.mp leaf).2 (lt_of_not_ge low))),
      bridge.same] at big
    have le := (child_mid H.std ch child late).trans (zero_path_direct H.std bridge gap pt.old leaf bot ch)
    rcases le.lt_or_eq with lt|e
    · exact (child_below_parent H h hh prior child small sm lt).trans big
    exact (same_level_bound H h hh prior lf.right.bot (flat_zero H.std lf.right.bot e.le child) e child small sm).trans_lt big
  have st := Sibling.take (i:=d+t+1) H.std
  apply bound.not_gt
  rw [(output h hh kl (rk'.trans sm)).1,
    o_cl_eq (consistent st.1 st.2) (hv _ lf.size).1.1
      (by rw [List.length_take];omega : d+s+u < (M.take (d+t+1)).length)]
  exact psi_lt_psi_z_iff.mpr (.inl upper)


set_option maxHeartbeats 950000 in
theorem LevelTail.advance_zero (H : Data M p) (h : Ready M (valuation M) rk n)
    (f : StableFrame M x b a r u m) (slot : OldSlot M x b i k a u m E)
    (start : HeartMatch M x i q u) (il : i+u ≤ M.length)
    (bridge : ZeroBridge M x b a (x+z') (a+z'))
    (src : ZeroBridge M x b i (x+z') (i+z'))
    (pt : ZeroTrack M rk x b i a u m z')
    (lf : ZeroPair M x b a r u z' l) (y : LevelTail M x b a u z' l D F)
    (change : Anc0 M (x+l) (x+u) ∨ (valuation (M.take (a+u))).o (a+l) < (valuation M).o (a+l)) :
    LowSpan M rk x b a u l ∨
    (z' < l ∧ ZeroTrack M rk x b i a u m l ∧ ZeroLinks M x b i a l) := by
  have := f.len
  have := f.size
  have al := f.gap.size
  obtain ⟨A,ea,er,ed,ef⟩ := y.old
  have lc := lf.left.child
  have rc := lf.right.child
  have lz := lf.left.endZero
  have rz := lf.right.endZero
  have ll := lf.old
  have rl : a+l < a+u := by omega
  have := (mem_children lc).1
  have mem : a+l ∈ CL M (a+z') := by simp [ef]
  have sm := (rank_at_child h mem).trans pt.smaller
  have suf := lf.suffixPath H.std y pt.suffixPath
  have path := pt.path.trans (anc0_of_child lc)
  have := path.le
  have right := (f.gap.same.ancestor (by omega) (by omega : m ≤ l)
    (f.gap.same.depth (by omega))).mp path
  have := f.gap.same.base f.gap.pos (by omega)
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
  have left := pt.left.down lc lz (lt_of_not_ge lo)
  have ch := start.child_inside H.std il (by omega) lc
  have bot : entry M 2 (i+l) = 0 := (e2_of_col (start _ (by omega : l < u))).trans lz
  have hit : i+l ∈ CL M (i+z') := List.mem_filter.mpr ⟨ch,decide_eq_true (counted_zero bot)⟩
  have hl : l < u := by omega
  have ma := f.gap.same.middle hl
  have mi := start.middle hl
  rw [if_pos left.guard] at ma mi
  have := start.base (by omega) (by omega)
  refine .inr ⟨by omega,⟨path,hl,sm,(rank_at_child h hit).trans pt.rank,suf,y.low,y.high,change,left,
      pt.right.down rc rz (by omega),pt.source.down ch bot (by omega),
      ⟨x+z',by simp [ed]⟩,⟨a+z',by simp [er]⟩⟩,?_⟩
  intro up
  exact ⟨bridge.down H.std lc rc lz rz up (by omega) (by omega) f.size,
    src.down H.std lc ch lz bot up (by omega) (by omega) f.size⟩

theorem CountedSpan.zero_path_continue (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (pt : ZeroTrack M rk (d+s) (d+t+1) i a u m z')
    (bridge : ZeroBridge M (d+s) (d+t+1) a (d+s+z') (a+z'))
    (lf : ZeroPair M (d+s) (d+t+1) a (r+1) u z' w')
    (tail : LevelTail M (d+s) (d+t+1) a u z' w' D' F')
    (change : Anc0 M (d+s+z') (d+s+u) ∨ (valuation (M.take (a+u))).o (a+z') < (valuation M).o (a+z')) :
    Anc0 M (d+s+w') (d+s+u) ∨ (valuation (M.take (a+u))).o (a+w') < (valuation M).o (a+w') := by
  by_cases active : Anc0 M (d+s+w') (d+s+u)
  · exact .inl active
  right
  apply (tail.low.trans tail.high).lt_of_ne
  intro same
  have tie := tail.high.antisymm (same.symm.trans_le tail.low)
  have nil := (cnt.zero_path_no_follow H hv ht h hh ctx rise eq last v gap slot pt bridge lf tail active tie).2
  rcases change with path|gain
  · exact active (lf.continue_left H.std tail path tie nil)
  exact tail.change gain same nil


#print axioms CountedSpan.zero_path_no_follow
#print axioms LevelTail.advance_zero
#print axioms CountedSpan.zero_path_continue
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
