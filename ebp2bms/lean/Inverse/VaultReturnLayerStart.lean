import Inverse.VaultReturnLayerEdge

/-! # Entering the active path below the stable slot -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {B L P Q R : List T} {w E : T} {A D F : List Nat} {l z' e : Nat}
namespace Layered

theorem Core.internal (c : Core M p n rk x b i k a u m)
    (path : Anc0 M (x+m) (x+l)) (old : l < u)
    (active : Anc0 M (x+l) (x+u)) (zero : entry M 2 (x+l) = 0)
    (rev : (valuation (M.take b)).o (x+l) ≤ (valuation M).o (a+l)) :
    ∃ j, x ≤ j ∧ j < x+l ∧ TRIO.le1 M j (x+l) := by
  have f := c.frame
  have := f.len
  have := f.size
  have := f.inside
  have := f.gap.room
  have := (mem_children f.left).1
  have := path.le
  by_contra! stop
  have link := (lower_iff ((anc0_of_child f.left).trans path) (by omega)).mpr stop
  apply rev.not_gt
  apply (c.low l (by omega) old link zero _).2 active
  rw [show a+u-1=a+(u-1) by omega]
  exact (f.gap.anc (by omega : u-1 < u) (by omega : l ≤ u-1)).mp
    (anc_between active _ (by omega) (by omega))

set_option maxHeartbeats 800000 in
theorem Core.begin_path (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m) :
    ∃ l, ActivePath.ZeroNode M rk x b i a u m l l := by
  have f := c.frame
  have := f.len
  have := f.size
  have := f.inside
  have := f.gap.room
  have := (mem_children f.left).1
  obtain ⟨A,d,ea⟩ := (nil_or_snoc _).resolve_left f.seen
  have top := (f.source.high _ f.left (by omega)).2
  obtain ⟨ch,len,zero⟩ := old_zero H.std top
    (show d ∈ CL (M.take (x+u)) (x+m) by simp [ea])
  have := (mem_children ch).1
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : x ≤ d)
  have old : l < u := by omega
  obtain ⟨D,F,row⟩ := BranchBounds.row H.std hv f c.bound (.refl _) ea
  have active := c.on_path H hv ht h hh row
  have rev := head_le (row.cancel f.second)
  have path := anc0_of_child ch
  obtain ⟨j,lo,lt,gd⟩ := c.internal path old active zero rev
  have X := (sInvXJ_std H.std.1 H.std.2).1
  obtain ⟨v,hp,sub⟩ := le1_par1_down gd lt.ne'
  have upper := grand_par H.std f.left top ch hp
  have := (row_one sub).le
  have := (row_one upper).le
  obtain rfl : x = v := by omega
  obtain rfl : x = j := by omega
  have high := T0H10Core.par1_row_eq_succ X.r1s hp
  have peer : a+l ∈ children M (a+m) := cl_mem_children (show a+l ∈ CL M (a+m) by simp [row.right])
  have bot := (f.gap.bot _ old).trans zero
  have small := bottom_rank H.std hv h.rank f.right (anc0_of_child peer) (by omega) bot
  have gr := (f.gap.guard old (Nat.zero_le l)).mp gd
  have mid := (f.gap.along 0 l old gd).symm
  simp only [Nat.add_zero] at gr mid
  have left : ActivePath.ZeroAbove M x (x+l) := ⟨gd,by omega,zero⟩
  have right : ActivePath.ZeroAbove M a (a+l) := ⟨gr,by omega,bot⟩
  refine ⟨l,⟨path,old,small,rev,left,right,⟨x+m,by simp [row.left]⟩,active,?_⟩,left,right,mid,?_⟩
  · intro v lo old' on _ k' p' _ par lt
    have peer' := (f.gap.anc old' lo).mp (anc_between on _ (by omega) (by omega))
    have past := ActivePath.prior_guard peer' (by omega) par lt
    have ne : p' ≠ a+m := by
      rintro rfl
      exact par1_e2_ne_one X.loc.2.1 par ((f.gap.bot _ f.inside).trans top)
    exact .inl (row_one (guard_below (cl_mem_children f.right) (guard_below peer past lt.ne) ne)).le
  intro d gd' gt
  obtain rfl := guard_above H.std hp gd' gt
  refine ⟨a+l,le1_self (by omega),mid,?_⟩
  have low := lev_le_of_le rev
  have sl := Sibling.take (i:=b) H.std
  rw [(output h hh (by omega) (small.trans c.small)).1,
    o_cl_eq (consistent sl.1 sl.2) (hv _ f.size).1.1
      (by rw [List.length_take];omega : x+l < (M.take b).length),lev_psi,lev_psi] at low
  exact low.antisymm (c.exit_bound H hv ht h hh ⟨f.left,path,hp,zero⟩ old)

end Layered


namespace Layered
open ActivePath (StepAcross Protected)

set_option maxHeartbeats 900000 in
theorem Core.advance (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (c : Core M p n rk x b i k a u m)
    (cur : ActivePath.ZeroNode M rk x b i a u m l z')
    (step : StepAcross M x a z' e) (old : e < u)
    (active : Anc0 M (x+e) (x+u))
    (rev : (valuation (M.take b)).o (x+e) ≤ (valuation M).o (a+e))
    (prot : Protected M x b a u e) :
    ActivePath.ZeroNode M rk x b i a u m l e := by
  have f := c.frame
  have := f.len
  have := f.size
  have := (mem_children f.left).1
  have := f.gap.room
  have := cur.path.le
  have := step.late
  have path := cur.path.trans step.source.path
  have bot := (f.gap.bot e old).trans step.bot
  have peer := (f.gap.anc old (by omega : m ≤ e)).mp path
  have small := bottom_rank H.std hv h.rank f.right peer (by omega) bot
  have hi : entry M 1 x < entry M 1 (x+e) := by
    by_contra! low
    obtain ⟨j,lo,lt,gd⟩ := c.internal path old active step.bot rev
    have prev := step.source.down gd lt.ne
    have := (le1_window gd.2.1 (row_one gd)).mp gd _ (row_one gd) (.refl _) lt.ne'
    by_cases eq : j = x
    · subst j;omega
    have between := anc_between (row_one cur.left.guard) j lo (row_one prev).le
    have := (le1_window cur.left.guard.2.1 (row_one cur.left.guard)).mp cur.left.guard
      j between (row_one prev) eq
    omega
  have left : ActivePath.ZeroAbove M x (x+e) := ⟨step.source.up cur.left.guard hi,hi,step.bot⟩
  have mid := (f.gap.along 0 e old left.guard).symm
  simp only [Nat.add_zero] at mid
  have right : ActivePath.ZeroAbove M a (a+e) := ⟨step.target.up cur.right.guard (by omega),by omega,bot⟩
  obtain ⟨j',ch⟩ := parent_of_path step.source.path (by omega) (by omega)
  refine ⟨⟨path,old,small,rev,left,right,⟨_,zero_take ch step.bot (by omega)⟩,active,prot⟩,
    left,right,mid,?_⟩
  intro q gd gt
  by_cases ne : q ≠ x+e
  · exact step.copy cur.bridge mid gd gt ne
  have := of_not_not ne
  subst q
  refine ⟨a+e,le1_self (by omega),mid,?_⟩
  have sm := small.trans c.small
  have st := Sibling.take (i:=b) H.std
  have lower := lev_le_of_le rev
  rw [o_cl_eq (consistent st.1 st.2) (hv _ f.size).1.1 (by rw [List.length_take];omega :
    x+e < (M.take b).length),(output h hh (by omega) sm).1,lev_psi,lev_psi] at lower
  apply lower.antisymm
  by_cases deep : entry M 1 x+1 < entry M 1 (x+e)
  · cases jump : upg M (a+e) with
    | none => exact step.ordinary H hv h cur.bridge mid deep (by omega) f.size (by omega) bot sm jump
    | some k' =>
      obtain ⟨p',hp,_⟩ := upg_spec jump
      have lt := par_lt _ _ _ _ hp
      have := (sInvXJ_std H.std.1 H.std.2).1
      have := T0H10Core.par1_row_eq_succ this.r1s hp
      obtain ⟨b',hb,g⟩ := le1_par1_down right.guard (by omega)
      rw [hp] at hb
      cases hb
      have := (row_one g).le
      exact (prot e le_rfl old (anc_between active _ (by omega) (by omega)) step.bot
        _ _ jump hp lt).resolve_left (by
          intro bad
          have eq : p' = a := by omega
          subst p';omega)
  have ex : ExitPoint M x (x+m) (x+e) :=
    ⟨f.left,path,par_of_window H.std (by omega) left.guard (by omega),step.bot⟩
  exact c.exit_bound H hv ht h hh ex old

end Layered

#print axioms Layered.Core.advance
#print axioms Layered.Core.begin_path
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
