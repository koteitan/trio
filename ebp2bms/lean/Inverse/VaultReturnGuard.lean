import Inverse.VaultReturnObstruction

/-! # Matching the ancestors in the middle row

Each strict middle ancestor has the same value on both sides even
after the two unequal extensions. This supplies common upper bounds
for the subscripts below the difference.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}

theorem middle_ancestor (hg : TRIO.le1 M m y) : Anc0 M m y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases e : y = m
    · subst y;exact .refl _
    obtain ⟨u,hu,he⟩ := le1_par1_down hg e
    exact (ih _ (par_lt _ _ _ _ hu) he).trans (anc0_of_par M 1 _ _ hu)

theorem Split.guard (g : Split M d j t) (hs : standard M) (hv : Prior M)
    (hst : s < t) (hg : TRIO.le1 M m (d+s)) (hm : m < d+s) :
    TRIO.le1 M (shk d (j-d) m) (j+s) ∧
    entry M 1 (shk d (j-d) m) = entry M 1 m ∧
    (valuation M).v (shk d (j-d) m) = (valuation M).v m := by
  have := g.before
  have := g.size
  induction s using Nat.strong_induction_on with
  | h s ih =>
    obtain ⟨b,hp,hmb⟩ := le1_par1_down hg hm.ne'
    have hb := par_lt _ _ _ _ hp
    have hq := g.weak hs hst
    rw [par_take M 1 _ (by omega),par_take M 1 _ (by omega),hp,Option.map_some] at hq
    have above := middle_ancestor hmb
    have hmb' := above.le
    by_cases hd : d ≤ b
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hd
      rw [show shk d (j-d) (d+r) = j+r by rw [shk,if_pos hd];omega] at hq
      rcases lt_or_eq_of_le hmb' with hlt|he
      · obtain ⟨hm',he,hv'⟩ := ih r (by omega) (by omega) hmb hlt
        exact ⟨le1_par1_up hm' hq (by omega),he,hv'⟩
      subst m
      rw [show shk d (j-d) (d+r) = j+r by rw [shk,if_pos hd];omega]
      refine ⟨le1_par1_up (le1_self (by omega)) hq (by omega),
        (g.same r (by omega)).2.1.symm,?_⟩
      have hl := read_prefix hs hv (by omega : d+s < d+t) hb (by omega)
        (.inl (by rw [par_take M 1 _ (by omega),hp]))
      have hr := read_prefix hs hv (by omega : j+s < j+t) (by omega : j+r < j+s) (by omega)
        (.inl (by rw [par_take M 1 _ (by omega),hq]))
      exact hr.symm.trans ((g.sync t le_rfl r (by omega)).2.symm.trans hl)
    rw [shk,if_neg hd] at hq
    rw [shk,if_neg (by omega)]
    exact ⟨le1_par1_up hmb hq (by omega),rfl,rfl⟩

theorem strict_ancestor {i : Nat} (hs : standard M) (hv : Prior M)
    (hl : i < u) (hu : u < M.length) (hp : par M 1 i = some m) :
    (valuation M).v m < (valuation (M.take u)).v i := by
  have ht := Sibling.take (i:=u) hs
  have hc := consistent ht.1 ht.2
  obtain ⟨_,hr⟩ := rk_std ht.1 ht.2
  have hi : i < (M.take u).length := by rw [List.length_take];omega
  have hb : par (M.take u) 1 i = some m := by rw [par_take M 1 _ hl,hp]
  rw [← read_prefix hs hv hl (par_lt _ _ _ _ hp) hu.le (.inl hb)]
  exact v_par1_lt hc (hv u hu).1.1 hr _ i m le_rfl hi
    (by have := par1_entry_lt hb;omega) hb

theorem earlier_of_guard (hg : TRIO.le1 M m y) (ha : Anc0 M a y)
    (he : entry M 1 a ≤ entry M 1 m) : Anc0 M a m := by
  have hm := middle_ancestor hg
  rcases anc0_total ha hm with h|h
  · exact h
  by_cases heq : a = m
  · subst a;exact .refl _
  exact (((le1_window hg.2.1 hm).mp hg a h ha heq).not_ge he).elim

/-- A grandchild of a bump whose middle label is strictly smaller
has strictly smaller output, regardless of its descendants. -/
theorem lower_grand (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s false)
    (h₁ : entry M 1 (j+s) ≠ 0) (h₂ : entry M 2 (j+s) = 1)
    (hb : b ∈ children M (d+s)) (eb : col M b = bump M (d+s))
    (ha : a ∈ children M b) (hal : a < d+t+1)
    (hc : c ∈ children M (j+s)) (ec : col M c = bump M (j+s))
    (hk : k ∈ children M c) (hlt : entry M 1 k < entry M 1 a) :
    (valuation M).o k < (valuation (M.take (d+t+1))).o a := by
  have g := ctx.window
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hr := ctx.small
  have := ctx.within
  have := g.before
  have := g.size
  have hmid := (g.same s ctx.within).2.1
  have hey := bump_e1 ec
  have hex := bump_e1 eb
  have hba := (mem_children ha).1
  have hxa := (mem_children ha).2
  have hxb := (mem_children hb).1
  have hka := (mem_children hk).2
  have hle := X.loc.2.1 b a (e2_of_col eb) ha
  obtain ⟨m,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 a)
  have he := T0H10Core.par1_row_eq_succ X.r1s hp
  have hma := anc0_of_par M 1 m a hp
  have hmb := anc0_par hma (par_lt _ _ _ _ hp).ne (mem_children_iff.mp ha).2
  have hmx := anc0_par hmb (by intro e;subst m;omega) (mem_children_iff.mp hb).2
  have hmx' : m < d+s := lt_of_le_of_ne hmx.le (by intro e;subst m;omega)
  have hxa' := (anc0_of_child hb).trans (anc0_of_child ha)
  have hw := (le1_window hxa hma).mp (le1_par1_up
    (le1_self ((par_lt _ _ _ _ hp).trans hxa)) hp hxa)
  have hg := (le1_window (hxb.trans (mem_children hb).2) hmx).mpr
    (fun u hu hv hn => hw u hu (hv.trans hxa') hn)
  obtain ⟨hg',he',hv'⟩ := g.guard H.std hv ctx.within hg hmx'
  have hgt := strict_ancestor H.std hv hal (by omega) hp
  have rank := ((h.rank _ (by omega : j+s < M.length)).2.2 h₁).2.2 (by omega) c hc ec k hk
  have hrv := (h.rank _ hka).1.trans rank
  have hmc := (middle_ancestor hg').trans (anc0_of_child hc)
  have hlim : (valuation M).v k ≤ (valuation M).v (shk d (j-d) m) := by
    apply ceiling H h hh ctx.prior ((guard_rank h.rank hg').trans_lt hr) hmc ec hk hrv hr
      (by omega) (by omega)
    intro r ha' hn hl
    have hry := anc0_par (anc0_par ha' hn (mem_children_iff.mp hk).2)
      (by intro e;subst r;omega) (mem_children_iff.mp hc).2
    exact earlier_of_guard hg' hry (by omega)
  have ht := Sibling.take (i:=d+t+1) H.std
  have hl : a < (M.take (d+t+1)).length := by rw [List.length_take];omega
  obtain ⟨u,hu⟩ := o_psi_sub (consistent ht.1 ht.2) hl
  obtain ⟨v,hv''⟩ := o_psi_sub h.cons hka
  rw [sf_ot ((hv _ (by omega : d+t+1 < M.length)).1.1.ot_v _ hl)] at hu
  rw [sf_ot (h.sub _ hka (hrv.trans hr))] at hv''
  rw [hu,hv'']
  exact psi_lt_psi_z_iff.mpr (.inl ((hlim.trans_eq hv').trans_lt hgt))

#print axioms Split.guard
#print axioms lower_grand
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
