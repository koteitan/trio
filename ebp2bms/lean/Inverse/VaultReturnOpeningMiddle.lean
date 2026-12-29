import Inverse.VaultReturnOpeningBound

/-! # Both differing columns must be above the original middle level -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {B L R : List T}

theorem Chase.guard_from (ch : Chase M rk y B i L) (g : TRIO.le1 M b y) :
    ∃ k, TRIO.le1 M k i ∧ entry M 1 k = entry M 1 b ∧ (valuation M).v k = (valuation M).v b := by
  induction ch with
  | start => exact ⟨b,g,rfl,rfl⟩
  | @move i k a q D P w ch step ih =>
    obtain ⟨m,hm,mid,ev⟩ := ih
    have ha := row_one hm
    have hw := (le1_window hm.2.1 ha).mp hm
    rcases step.next with ⟨_,f,eq⟩|⟨_,f⟩
    · by_cases e : m = i
      · subst m
        exact ⟨a,le1_self step.size,f.mid.symm.trans mid,eq.trans ev⟩
      refine ⟨m,(le1_window step.size (ha.trans f.path)).mpr ?_,mid,ev⟩
      intro t ht hta hne
      by_cases e' : t = a
      · subst t
        exact (hw _ ha (.refl _) (Ne.symm e)).trans_eq f.mid
      exact hw _ ht (anc0_par hta e' (mem_children_iff.mp f.child).2) hne
    refine ⟨m,(le1_window step.size (ha.trans f.path)).mpr ?_,mid,ev⟩
    intro t ht hta hne
    rcases anc0_total hta f.path with h'|h'
    · exact hw _ ht h' hne
    by_cases e : t = i
    · subst t;exact hw _ ht (.refl _) hne
    have lt := (le1_window step.size f.path).mp f.guard _ h' hta e
    by_cases eq : i = m
    · rwa [← eq]
    exact (hw _ ha (.refl _) eq).trans lt

theorem OpeningPair.middle (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (g : Chain M d j t) (hst : s < t)
    (base : (valuation M).v (j+s) = (valuation (M.take y)).v (d+s)) (ch : Chase M rk (j+s) B a L)
    (prev : Before M p rk (rk true a)) (hr : rk true a < rk true n)
    (f : OpeningPair M (d+s) a y u m) (fit : Fit M (d+s) a r u)
    (gap : HeartGap M (d+s) a r u) (hy : d+s+u < y) (hl : y < M.length)
    (same : kids M a = kids (M.take (a+u)) a ++ R) :
    entry M 1 (d+s+u) = entry M 1 (d+s) + 1 ∧
    entry M 1 (d+s) < entry M 1 (a+u) := by
  have := g.size
  have := g.before
  have := f.left.old
  have := f.left.high
  have := (mem_children f.left.child).1
  obtain ⟨_,_,_,alt⟩ := f.drop H.std fit gap
  obtain ⟨leaf,_,le⟩ := f.left.leaf H.std (by omega)
  have increasing : entry M 1 (d+s+u) ≤ entry M 1 (a+u) := by
    by_contra! bad
    have X := (sInvXJ_std H.std.1 H.std.2).1
    obtain ⟨q,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 (d+s+u))
    have := T0H10Core.par1_row_eq_succ X.r1s hp
    have hq := anc0_of_par M 1 q (d+s+u) hp
    have qm := anc0_par hq (par_lt _ _ _ _ hp).ne (mem_children_iff.mp leaf).2
    have qx := anc0_par qm (by intro e;subst q;omega) (mem_children_iff.mp f.left.child).2
    have big := strict_ancestor H.std hv hy hl hp
    obtain ⟨b,guard,mid,ev⟩ : ∃ b, TRIO.le1 M b (j+s) ∧ entry M 1 b = entry M 1 q ∧
        (valuation M).v b = (valuation M).v q := by
      rcases qx.le.lt_or_eq with lt|eq
      · have ll : d+s+u < M.length := by omega
        have hw := (le1_window ll hq).mp
          (le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans ll)) hp ll)
        have gd := (le1_window (by omega : d+s < M.length) qx).mpr
          (fun _ hm h' ne => hw _ hm (h'.trans ((anc0_of_child f.left.child).trans (anc0_of_child leaf))) ne)
        exact g.guard H.std hv hst gd lt
      subst q
      have root := read_prefix H.std hv hy (by omega : d+s < d+s+u)
        hl.le (.inl (by rw [par_take M 1 _ hy];exact hp))
      exact ⟨j+s,le1_self (by omega),(g.same s hst).2.1.symm,base.trans root⟩
    obtain ⟨k,hk,ek,vk⟩ := ch.guard_from guard
    exact big.not_ge ((f.leaf_bound H hv h hh prev hr fit gap hy hl same hk (by omega)).trans_eq (vk.trans ev))
  omega


#print axioms Chase.guard_from
#print axioms OpeningPair.middle
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
