import Inverse.VaultReturnThinFrame

/-! # Find a strict guard after a lowered middle entry at arbitrary depth -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


variable {L P : List T} {w E : T} {D F : List Nat} {l z' : Nat}

variable {D' F' : List Nat} {w' : Nat}

theorem guard_comp (g : TRIO.le1 M x a) (f : TRIO.le1 M a i) : TRIO.le1 M x i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases eq_or_ne i a with rfl|ne
    · exact g
    obtain ⟨m,hp,gm⟩ := le1_par1_down f ne
    exact le1_par1_up (ih _ (par_lt _ _ _ _ hp) gm) hp f.2.1

set_option maxHeartbeats 850000 in
theorem CountedSpan.thin_guard (H : Data M p) (hv : Prior M)
    (ht : Twins (M.take p) (valuation (M.take p)))
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Broad.Stage M p n rk d j t s true) (rise : RaisedAt M d j t s c)
    (eq : (valuation M).v (j+s) = (valuation (M.take (d+t+1))).v (d+s))
    (last : LastRise M rk (j+s) (kids (M.take (d+t+1)) (d+s)) i k a L P w)
    (v : FinalReplay M (d+s) (j+s) (d+t+1) i a r u P)
    (gap : HeartGap M (d+s) a (r+1) u) (slot : OldSlot M (d+s) (d+t+1) i k a u m E)
    (cnt : CountedSpan M (d+s) (d+t+1) i k a (r+1) u m l D F)
    (pt : ThinBridge M (d+s) (d+t+1) a (d+s+z') (a+z'))
    (old : z' < u) (path : Anc0 M (d+s+m) (d+s+z'))
    (leaf : d+s+u ∈ children M (d+s+z')) (bot : entry M 2 (d+s+u) = 0)
    (ch : a+u ∈ children M (a+z')) (low : entry M 1 (d+s+u) ≤ entry M 1 (d+s+z')) :
    ∃ b, TRIO.le1 M b (a+z') ∧ b < a+z' ∧ entry M 1 (a+u) ≤ entry M 1 b ∧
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
  by_cases inner : entry M 1 (d+s)+1 < entry M 1 (d+s+u)
  · obtain ⟨q,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (d+s+u))
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have ll := (mem_children leaf).2
    have lq := par_lt _ _ _ _ hp
    have gq := guard_below leaf (le1_par1_up (le1_self (lq.trans ll)) hp ll) lq.ne
    obtain ⟨b,gb,eb,eqb⟩ := pt.copy q gq (by omega)
    have := (row_one gb).le
    rw [read_prefix H.std hv f.len lq f.size.le (.inl (by rw [par_take M 1 _ f.len,hp]))] at eqb
    exact ⟨b,gb,this.lt_of_ne (by intro e;subst b;omega),by split at dr <;> omega,
      eqb.symm.trans_lt (strict_ancestor H.std hv f.len f.size hp)⟩
  suffices ∃ b, TRIO.le1 M b a ∧ entry M 1 (a+u) ≤ entry M 1 b ∧
      (valuation M).v b < (valuation (M.take (d+t+1))).v (d+s+u) by
    obtain ⟨b,g,mid,gt⟩ := this
    exact ⟨b,guard_comp g pt.right.guard,(row_one g).le.trans_lt lt,mid,gt⟩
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
  have ex : ExitPoint M (d+s) (d+s+m) (d+s+u) := ⟨f.left,path.trans (anc0_of_child leaf),par,bot⟩
  apply cnt.guard_at_exit H hv ht h hh ctx rise eq last v gap slot
    (depth:=entry M 0 (d+s+u)-entry M 0 (d+s)) (by omega) (by omega) ex (by omega)



#print axioms CountedSpan.thin_guard
#print axioms guard_comp
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
