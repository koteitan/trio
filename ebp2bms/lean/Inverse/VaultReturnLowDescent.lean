import Inverse.VaultReturnLowPair

/-! # Descend from a high grandchild to a lower last child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}


theorem LowPair.tail (H : Data M p) (hv : Prior M) (safe : PriorSafe M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (sm : rk true (a+l) < rk true n)
    (f : StableFrame M x b a r u m) (pt : LevelTrack M rk x b a u m l)
    (pair : LowPair M x b a r u l q) (common : LeadingEq M x b a l q)
    (par : x+l ∈ CL (M.take b) c)
    (same : (valuation (M.take b)).v (x+l) = (valuation M).v (a+l)) {A : List Nat}
    (ea : CL (M.take (x+u)) (x+l) = A ++ [x+q]) :
    ∃ D F, LevelTail M x b a u l q D F := by
  have := pair.old
  have := (mem_children f.left).1
  have := pt.path.le
  have := f.len
  have := f.size
  have := f.before
  have al := f.gap.size
  have ql : x+q < (M.take (x+u)).length := by rw [List.length_take];omega
  have er := f.link.cl (x+l) (by omega) (by have := (mem_children pair.left.child).1;omega)
  rw [ea,List.map_append,List.map_singleton,show x+l+(a-x) = a+l by omega,
    show x+q+(a-x) = a+q by omega] at er
  obtain ⟨D,F,ed,ef,_⟩ := common.at_child H.std hv f.len f.size ea
  have win := common.upper H hv safe h hh sm pair.left par f.size same pt.high ed ef
  refine ⟨D,F,⟨A,ea,er,ed,ef⟩,?_,head_le win,?_,?_⟩
  · have ng : ¬ TRIO.le1 (M.take (x+u)) x (x+q) := by
      intro gd
      have g := (take_guard (by omega : x+u ≤ M.length) (by omega : x+q < x+u)).mp gd
      have := (mem_children pair.left.child).1
      exact pair.left.low.not_gt ((le1_window g.2.1 (row_one g)).mp g _ (row_one g) (.refl _) (by omega))
    have := (mem_children pair.left.child).1
    have eq := (f.link.low _ (by omega) ql ng).1
    rw [show x+q+(a-x) = a+q by omega] at eq
    exact eq.trans_le (prior_le H.std hv (by omega) f.len.le f.size)
  · intro tie gt;rw [tie] at win;exact win (gt.cons _)
  intro gain tie nil
  obtain ⟨R,e,fr,root⟩ := extend H.std hv al.le er
  have st := Sibling.take (i:=a+u) H.std
  rw [o_cl_eq (consistent st.1 st.2) (hv _ al).1.1 (by rw [List.length_take];have := pt.old;omega :
    a+l < (M.take (a+u)).length),(output h hh (by have := pt.old;omega) sm).1,root,t2B,
    er,ef,nil,List.map_append,List.map_append,List.map_singleton,List.map_singleton,fr,tie] at gain
  exact lt_irrefl _ gain

theorem CountedSpan.low_no_follow (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (pt : LevelPoint M rk (d+s) a u m z')
    (lf : LowPair M (d+s) (d+t+1) a (r+1) u z' w')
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
  obtain ⟨b,gd,low,gt⟩ := cnt.next_guard H hv ht h hh ctx rise eq last v gap slot pt leaf bot ch ((child_mid H.std lf.left.child leaf (by have := lf.old;omega)).trans (lf.left.low.trans lf.left.high.le))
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

theorem CountedSpan.low_continue (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (pt : LevelPoint M rk (d+s) a u m z')
    (lf : LowPair M (d+s) (d+t+1) a (r+1) u z' w')
    (tail : LevelTail M (d+s) (d+t+1) a u z' w' D' F')
    (change : Anc0 M (d+s+z') (d+s+u) ∨ (valuation (M.take (a+u))).o (a+z') < (valuation M).o (a+z')) :
    Anc0 M (d+s+w') (d+s+u) ∨ (valuation (M.take (a+u))).o (a+w') < (valuation M).o (a+w') := by
  by_cases active : Anc0 M (d+s+w') (d+s+u)
  · exact .inl active
  right
  apply (tail.low.trans tail.high).lt_of_ne
  intro same
  have tie := tail.high.antisymm (same.symm.trans_le tail.low)
  have nil := (cnt.low_no_follow H hv ht h hh ctx rise eq last v gap slot pt lf tail active tie).2
  rcases change with path|gain
  · exact active (lf.continue_left H.std tail path tie nil)
  exact tail.change gain same nil



#print axioms LowPair.tail
#print axioms CountedSpan.low_no_follow
#print axioms CountedSpan.low_continue
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
