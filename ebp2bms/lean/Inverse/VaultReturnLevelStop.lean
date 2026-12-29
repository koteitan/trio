import Inverse.VaultReturnLevelJump

/-! # The first column outside a matched level path cannot add a child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

theorem LevelTrack.end_here (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)

    (pt : LevelTrack M rk (d+s) (d+t+1) a u m z')
    (left : Level M (d+s+z'))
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
    obtain ⟨b,gd,mid,lt⟩ := cnt.next_guard H hv ht h hh ctx rise eq last v gap slot
      pt.toLevelPoint child (left.child_zero H.std child) (cl_mem_children right) (left.2 _ child)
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

theorem LevelTrack.copy_level (hs : standard M) (pt : LevelTrack M rk x b a u m l)
    (same : HeartMatch M x i r u) (xl : x+u ≤ M.length) (il : i+u ≤ M.length)
    (child : i+m ∈ children M i) (lt : l+1 < u) (on : Anc0 M (x+l) (x+l+1))
    (lev : Level M (x+l)) : Level M (i+l) ∧ Anc0 M (i+l) (i+l+1) := by
  have ex := pt.copy hs same xl il child
  have path := (same.ancestor lt.le (by omega : l ≤ l+1) (same.depth lt)).mp on
  refine ⟨⟨ex.bot,?_⟩,path⟩
  intro j hj
  have lc := child_of_grand hs pt.zero on (by omega)
  have rc := child_of_grand hs ex.bot path (by omega)
  have := child_mid hs (cl_mem_children rc) hj (mem_children hj).1
  have := lev.2 _ (cl_mem_children lc)
  have := T0H10Core.par1_row_eq_succ (sInvXJ_std hs.1 hs.2).1.r1s pt.parent
  have := T0H10Core.par1_row_eq_succ (sInvXJ_std hs.1 hs.2).1.r1s ex.par
  have := same.base (by omega) (by omega)
  have e := same.middle lt
  simp only [← Nat.add_assoc] at e
  split at e <;> omega


#print axioms LevelTrack.end_here
#print axioms LevelTrack.copy_level
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
