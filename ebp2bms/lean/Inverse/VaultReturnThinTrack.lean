import Inverse.VaultReturnThinNext

/-! # An active thin row cannot acquire an extra child after a tie -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


structure ThinTrack (M : Mat) (rk : Bool → Nat → Nat) (x b i a u m l : Nat) : Prop where
  path : Anc0 M (x+m) (x+l)
  old : l < u
  smaller : rk true (a+l) < rk true a
  rank : rk true (i+l) < rk true i
  suffixPath : SuffixPath M a u m l
  low : (valuation (M.take (a+u))).o (a+l) ≤ (valuation (M.take b)).o (x+l)
  high : (valuation (M.take b)).o (x+l) ≤ (valuation M).o (a+l)
  change : Anc0 M (x+l) (x+u) ∨ (valuation (M.take (a+u))).o (a+l) < (valuation M).o (a+l)
  left : ThinAbove M x (x+l)
  right : ThinAbove M a (a+l)
  source : ThinAbove M i (i+l)
  mem : ∃ q, x+l ∈ CL (M.take b) q
  prev : ∃ q, a+l ∈ CL (M.take (a+u)) q

theorem thin_direct (hs : standard M) (f : ThinBridge M x b a (x+l) (a+l))
    (gap : HeartGap M x a r u) (old : l < u)
    (leaf : x+u ∈ children M (x+l)) (peer : a+u ∈ children M (a+l)) :
    entry M 1 (a+u) ≤ entry M 1 (a+l) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have := X.r0p _ _ (mem_children_iff.mp leaf).2
  have := X.r0p _ _ (mem_children_iff.mp peer).2
  have := X.r1s _ _ (mem_children_iff.mp leaf).2
  have := gap.same.depth old
  have := f.left.here.2 _ leaf
  have := f.offset
  have := (mem_children leaf).2
  have := gap.same.base gap.pos (by omega)
  have dr := gap.drop
  rw [entry_col M (a+u),heartCol] at dr
  simp only [TRIO.collt] at dr
  split at dr <;> omega

theorem CountedSpan.thin_no_follow (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)

    (pt : ThinTrack M rk (d+s) (d+t+1) i a u m z')
    (bridge : ThinBridge M (d+s) (d+t+1) a (d+s+z') (a+z'))
    (lf : ThinFrame M (d+s) (d+t+1) a (r+1) u z')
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
    · obtain ⟨b,gd,lt,mid,gt⟩ := cnt.thin_guard H hv ht h hh ctx rise eq last v gap slot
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
    have le := (child_mid H.std ch child late).trans (thin_direct H.std bridge gap pt.old leaf ch)
    rcases le.lt_or_eq with lt|e
    · exact (child_below_parent H h hh prior child small sm lt).trans big
    exact (lf.right.same_sub H h hh prior e child small sm).trans_lt big
  have st := Sibling.take (i:=d+t+1) H.std
  apply bound.not_gt
  rw [(output h hh kl (rk'.trans sm)).1,
    o_cl_eq (consistent st.1 st.2) (hv _ lf.size).1.1
      (by rw [List.length_take];omega : d+s+u < (M.take (d+t+1)).length)]
  exact psi_lt_psi_z_iff.mpr (.inl upper)


#print axioms thin_direct
#print axioms CountedSpan.thin_no_follow
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
