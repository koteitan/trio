import Inverse.VaultReturnLowFront

/-! # Comparisons below the original middle label survive a sequence of returns -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



def GuardTransfer (M : Mat) (x a : Nat) :=
  ∀ j, TRIO.le1 M j x → ∃ k, TRIO.le1 M k a ∧ entry M 1 k = entry M 1 j ∧
    (valuation M).v k = (valuation M).v j

theorem Chase.transfer {B L : List T} (hs : standard M) (hv : Prior M)
    (g : Chain M d j t) (hst : s < t) (path : Chase M rk (j+s) B a L)
    (eq : (valuation M).v (j+s) = (valuation M).v (d+s)) :
    GuardTransfer M (d+s) a := by
  intro i hi
  have := g.size
  obtain ⟨c,hc,mid,val⟩ : ∃ c, TRIO.le1 M c (j+s) ∧ entry M 1 c = entry M 1 i ∧
      (valuation M).v c = (valuation M).v i := by
    rcases (middle_ancestor hi).le.lt_or_eq with lt|rfl
    · exact g.guard hs hv hst hi lt
    exact ⟨_,le1_self (by omega : j+s < M.length),(g.same s hst).2.1.symm,eq⟩
  obtain ⟨k,hk,mid',val'⟩ := path.guard_from hc
  exact ⟨k,hk,mid'.trans mid,val'.trans val⟩

theorem GuardTransfer.lower {l : Nat} (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (v : BumpAt M p n rk j) (tr : GuardTransfer M x a)
    (left : i ∈ children M x) (right : j ∈ children M a)
    (hi : entry M 1 i = entry M 1 x+1) (hj : entry M 1 j = entry M 1 a+1)
    (lb : Under M i d) (rb : Under M j c) (lf : l ∈ children M d)
    (rf : k ∈ children M c) (ll : l < b) (bl : b < M.length)
    (lt : entry M 1 k < entry M 1 l) (low : entry M 1 k < entry M 1 j) :
    (valuation M).o k < (valuation (M.take b)).o l := by
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have := bump_e1 lb.2
  have := bump_e1 rb.2
  have := X.loc.2.1 _ _ (e2_of_col lb.2) lf
  obtain ⟨q,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 l)
  have := T0H10Core.par1_row_eq_succ X.r1s hp
  have hq := anc0_of_par M 1 q l hp
  have hd := anc0_par hq (par_lt _ _ _ _ hp).ne (mem_children_iff.mp lf).2
  have hc := anc0_par hd (by intro e;subst q;omega) (mem_children_iff.mp lb.1).2
  have hx := anc0_par hc (by intro e;subst q;omega) (mem_children_iff.mp left).2
  have hl := (mem_children lf).2
  have hw := (le1_window hl hq).mp (le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans hl)) hp hl)
  have gd := (le1_window ((mem_children left).1.trans (mem_children left).2) hx).mpr
    (fun u hu hu' hn => hw _ hu (hu'.trans ((anc0_of_child left).trans
      ((anc0_of_child lb.1).trans (anc0_of_child lf)))) hn)
  obtain ⟨q',guard,mid,ev⟩ := tr _ gd
  have gr := le1_par1_up guard (par1_of_child (mem_children_iff.mp right).2 (by omega))
    (mem_children right).2
  have kl := (mem_children rf).2
  have rank := (h.rank _ kl).1.trans (v.rank h rb rf)
  have bound : (valuation M).v k ≤ (valuation M).v q' := by
    apply ceiling H h hh v.prior ((guard_rank h.rank gr).trans_lt v.small)
      ((middle_ancestor gr).trans (anc0_of_child rb.1)) rb.2 rf rank v.small low (by omega)
    intro w path ne le
    have sub := anc0_par (anc0_par path ne (mem_children_iff.mp rf).2)
      (by intro e;subst w;omega) (mem_children_iff.mp rb.1).2
    exact earlier_of_guard gr sub (by omega)
  have st := Sibling.take (i:=b) H.std
  rw [(output h hh kl ((v.rank h rb rf).trans v.small)).1,
    o_cl_eq (consistent st.1 st.2) (hv _ bl).1.1 (by rw [List.length_take];omega :
      l < (M.take b).length)]
  exact psi_lt_psi_z_iff.mpr (.inl ((bound.trans_eq ev).trans_lt (strict_ancestor H.std hv ll bl hp)))


#print axioms Chase.transfer
#print axioms GuardTransfer.lower
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
