import Inverse.VaultReturnGrand

/-! # Child labels below the shared parent

The middle parent of the left child is an ancestor on the matched
path. The right child can even upgrade forward. The outer induction
bounds that upgrade by the earlier target.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}

theorem child_ceiling (H : Data M p) (h : Ready M (valuation M) rk i)
    (hh : Earlier M (valuation M) rk i) (ih : Before M p rk (rk true d))
    (hg : TRIO.le1 M m d) (hc : k ∈ children M d)
    (hrk : rk false k < rk true d) (hrq : rk true d < rk true i)
    (hl : entry M 1 k < entry M 1 d) (hkm : entry M 1 k ≤ entry M 1 m) :
    (valuation M).v k ≤ (valuation M).v m := by
  have hmd := middle_ancestor hg
  have hm := (guard_rank h.rank hg).trans_lt ((h.rank d hg.2.1).1.trans hrq)
  have above (g) (ha : Anc0 M g k) (hne : g ≠ k) (he : entry M 1 g ≤ entry M 1 k) :
      Anc0 M g m := earlier_of_guard hg
        (anc0_par ha hne (mem_children_iff.mp hc).2) (he.trans hkm)
  have hr := hrk.trans hrq
  obtain ⟨X,J⟩ := sInvXJ_std H.std.1 H.std.2
  have I := X.toSInv
  have hk := (mem_children hc).2
  have h₂ : entry M 2 k = 0 := by
    by_contra hne
    have := J _ _ hne (mem_children_iff.mp hc).2
    omega
  by_cases hz : entry M 1 k = 0
  · rw [(h.cons _ hk).2,vRhs,if_pos hz];exact z_le _
  have hmk := hmd.trans (anc0_of_child hc)
  cases hu : upg M k with
  | none =>
    obtain ⟨g,hg⟩ := par1_exists I.e00 I.r01 (Nat.pos_of_ne_zero hz)
    obtain ⟨ha,hgk,h₁,_⟩ := par1_facts hg
    have hgm := above g ha hgk.ne h₁.le
    have hw := (le1_window hk ha).mp (le1_par1_up
      ⟨by omega,by omega,.refl⟩ hg hk)
    have hguard := (le1_window (hmk.le.trans_lt hk) hgm).mpr
      (fun t ht' ha' hc' => hw t ht' (ha'.trans hmk) hc')
    have hlt := strict_guard h hguard (by intro he;subst g;omega) hm
    have hot := opt h hk hr
    rw [(h.cons _ hk).2,vRhs,if_neg hz,if_pos h₂,hu]
    change sf (add (vOpt (valuation M) (par M 1 k)) one) ≤ _
    rw [add_one_eq_succ hot,sf_ot (isOT_succ hot),hg]
    exact succ_le_of_lt hlt
  | some g =>
    obtain ⟨_,_,_,h₁,hf|⟨ha,hgk⟩⟩ := upg_facts hu
    · subst g
      obtain ⟨u,b,ha⟩ := anchor X hu
      have hb' := e1_of_col ha.shape
      have ha' := above b ha.above ha.earlier.ne hb'.le
      have nh : ¬ (d ∈ children M b ∧ col M d = bump M b) := by
        intro nh
        have := bump_e1 nh.2
        omega
      have clean := ha.clear hu X hc nh
      have spine' := spine_of I.r0p I.z2 I.bumpE2 J h hk ha.par ha.same ha.shape clean
        m ha' hmk (hmd.le.trans_lt (mem_children hc).1).ne
      have oldrank := spine_rank I.r0p I.z2 I.bumpE2 J h hk ha.par ha.same ha.shape clean
        m ha' hmk (hmd.le.trans_lt (mem_children hc).1).ne
      have eq := ha.eq.symm.trans ha.shape
      have := e1_of_col eq
      have := e2_of_col eq
      have := X.z2 (k+1)
      have := par1_entry_lt ha.par
      have := ha.earlier
      have nn : Neighbors M u b (k+1) :=
        ⟨ha.left,ha.right,by omega,ha.next,ha.eq,by omega,by omega⟩
      have small := (((h.rank k hk).2.2 hz).2.1 h₂ _ hu).trans hrk
      have := H.len
      have hg := (grow H h hh (by omega : b < p)).2 (oldrank.trans_lt hm)
      rw [upgraded h hk hr hz h₂ hu]
      exact ((ih nn small).trans hg).trans (spine'.2 hm)
    rw [upgraded h hk hr hz h₂ hu]
    exact (spine I.r0p I.z2 I.uab I.bumpE2 J h hk hu ha hgk m
      (above g ha hgk.ne h₁.le) hmk (hmd.le.trans_lt (mem_children hc).1).ne).2 hm



theorem child_below_parent (H : Data M p) (h : Ready M (valuation M) rk i)
    (hh : Earlier M (valuation M) rk i) (ih : Before M p rk (rk true d))
    (hc : k ∈ children M d) (hrk : rk false k < rk true d)
    (hrq : rk true d < rk true i) (hl : entry M 1 k < entry M 1 d) :
    (valuation M).v k < (valuation M).v d := by
  have X := (sInvXJ_std H.std.1 H.std.2).1
  obtain ⟨m,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 d)
  have := T0H10Core.par1_row_eq_succ X.r1s hp
  have hd := (mem_children hc).1.trans (mem_children hc).2
  have hg := le1_par1_up (le1_self ((par_lt _ _ _ _ hp).trans hd)) hp hd
  exact (child_ceiling H h hh ih hg hc hrk hrq hl (by omega)).trans_lt
    (strict_guard h hg (par_lt _ _ _ _ hp).ne' ((h.rank _ hd).1.trans hrq))

theorem lower_child (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (ctx : Trial M p n rk d j t s true) (bad : OutputCase M d j t s)
    (ha : a ∈ children M (d+s)) (hal : a < d+t+1) (hk : k ∈ CL M (j+s))
    (hl : entry M 1 k < entry M 1 (j+s)) (hlt : entry M 1 k < entry M 1 a) :
    (valuation M).v k < (valuation M).v (j+s) ∧
    (valuation M).v k < (valuation (M.take (d+t+1))).v a := by
  have g := ctx.window
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have hr := ctx.small
  have := g.size
  have := g.before
  have := ctx.within
  have hm := cl_mem_children hk
  have cnt : Counted M (j+s) k := of_decide_eq_true (List.mem_filter.mp hk).2
  have small := (h.rank k (mem_children hm).2).1.trans
    ((h.rank _ (by omega : j+s < M.length)).2.1 k hm cnt.1 cnt.2)
  have hlow := child_below_parent H h hh ctx.prior hm small hr hl
  refine ⟨hlow,?_⟩
  obtain ⟨m,hp⟩ := par1_exists X.e00 X.r01 (by omega : 0 < entry M 1 a)
  have he := T0H10Core.par1_row_eq_succ X.r1s hp
  have hma := anc0_of_par M 1 m a hp
  have hmx := anc0_par hma (par_lt _ _ _ _ hp).ne (mem_children_iff.mp ha).2
  have hgt := strict_ancestor H.std hv hal (by omega) hp
  rcases lt_or_eq_of_le hmx.le with l|e
  · have hL := (mem_children ha).2
    have hw := (le1_window hL hma).mp (le1_par1_up
      (le1_self ((par_lt _ _ _ _ hp).trans hL)) hp hL)
    have hg := (le1_window (by omega : d+s < M.length) hmx).mpr
      (fun u hu hv hn => hw u hu (hv.trans (anc0_of_child ha)) hn)
    obtain ⟨hg',he',hv'⟩ := g.guard H.std hv ctx.within hg l
    exact ((child_ceiling H h hh ctx.prior hg' hm small hr hl (by omega)).trans_eq hv').trans_lt hgt
  subst m
  have eq := read_prefix H.std hv hal (par_lt _ _ _ _ hp) (by omega)
    (.inl (by rw [par_take M 1 _ hal,hp]))
  exact (hlow.trans_eq (bad.equal.trans eq)).trans hgt

#print axioms child_ceiling
#print axioms lower_child
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
