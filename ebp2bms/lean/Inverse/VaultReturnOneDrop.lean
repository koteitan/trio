import Inverse.VaultReturnOneOld

/-! # Leaving a raised bottom-one column

A counted child of a raised bottom-one column cannot have a
higher subscript. To reach the preceding step it must match its
parent's subscript and have bottom zero.
-/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}


theorem nonbump_level_bound (H : Data M p) (h : Ready M (valuation M) rk i)
    (hh : Earlier M (valuation M) rk i) (ih : Before M p rk (rk true d))
    (raised : ∀ u, d ∈ children M u → col M d ≠ bump M u) (h₂ : entry M 2 k = 0) (hl : entry M 1 k = entry M 1 d) (hc : k ∈ children M d)
    (hrk : rk false k < rk true d) (hrq : rk true d < rk true i) :
    (valuation M).v k ≤ (valuation M).v d := by
  have hg := le1_self ((mem_children hc).1.trans (mem_children hc).2)
  have hmd := middle_ancestor hg
  have hm := (guard_rank h.rank hg).trans_lt ((h.rank d hg.2.1).1.trans hrq)
  have above (g) (ha : Anc0 M g k) (hne : g ≠ k) (he : entry M 1 g ≤ entry M 1 k) :
      Anc0 M g d := earlier_of_guard hg
        (anc0_par ha hne (mem_children_iff.mp hc).2) (he.trans_eq hl)
  have hr := hrk.trans hrq
  obtain ⟨X,J⟩ := sInvXJ_std H.std.1 H.std.2
  have I := X.toSInv
  have hk := (mem_children hc).2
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
        exact fun he => raised b he.1 he.2
      have clean := ha.clear hu X hc nh
      have spine' := spine_of I.r0p I.z2 I.bumpE2 J h hk ha.par ha.same ha.shape clean
        d ha' hmk (hmd.le.trans_lt (mem_children hc).1).ne
      have oldrank := spine_rank I.r0p I.z2 I.bumpE2 J h hk ha.par ha.same ha.shape clean
        d ha' hmk (hmd.le.trans_lt (mem_children hc).1).ne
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
    exact (spine I.r0p I.z2 I.uab I.bumpE2 J h hk hu ha hgk d
      (above g ha hgk.ne h₁.le) hmk (hmd.le.trans_lt (mem_children hc).1).ne).2 hm


theorem one_child_le (H : Data M p) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (prev : Before M p rk (rk true k))
    (hk : k ∈ children M i) (rise : entry M 1 i < entry M 1 k)
    (hz : entry M 2 k = 1) (hr : rk true k < rk true n)
    (ha : a ∈ CL M k) :
    entry M 2 a = 0 ∧ (valuation M).v a ≤ (valuation M).v k ∧
    ((valuation M).v k ≤ (valuation M).v a → entry M 1 a = entry M 1 k) := by
  have child := cl_mem_children ha
  have le := H.inv.z1c k a hz child
  have zero : entry M 2 a = 0 := of_not_not fun hn => le.not_gt (row_two H.std ha hn)
  have cnt : Counted M k a := of_decide_eq_true (List.mem_filter.mp ha).2
  have small := (h.rank _ (mem_children hk).2).2.1 _ child cnt.1 cnt.2
  have hv := (h.rank _ (mem_children child).2).1.trans small
  refine ⟨zero,?_⟩
  rcases le.lt_or_eq with lt|eq
  · have strict := child_below_parent H h hh prev child hv hr lt
    exact ⟨strict.le,fun ge => (strict.not_ge ge).elim⟩
  refine ⟨nonbump_level_bound H h hh prev ?_ zero eq child hv hr,fun _ => eq⟩
  intro u hu eb
  have he := (mem_children_iff.mp hk).2.symm.trans (mem_children_iff.mp hu).2
  cases he
  exact rise.ne (bump_e1 eb).symm

theorem one_child_reaches (H : Data M p) (h : Ready M (valuation M) rk n)
    (hh : Earlier M (valuation M) rk n) (prev : Before M p rk (rk true k))
    (hk : k ∈ children M i) (rise : entry M 1 i < entry M 1 k)
    (hz : entry M 2 k = 1) (hr : rk true k < rk true n)
    {w b v e : T} (hot : isOT (psi w b z) = true)
    (lower : (valuation M).v k < w)
    (high : step v e w b z ≤ argAt M k) :
    ∃ a ∈ CL M k, entry M 2 a = 0 ∧ entry M 1 a = entry M 1 k ∧
      (valuation M).v a = (valuation M).v k ∧ step v e w b z ≤ argAt M a := by
  have hl := (mem_children hk).2
  have ho := (output h hh hl hr).2
  by_contra! no
  apply high.not_gt
  unfold argAt t2B
  have aux (A : T) (hb : A < step v e w b z) :
      ∀ X, (∀ q ∈ summands X, q ∈ kids M k) →
      spArg ((valuation M).v k) A X < step v e w b z := by
    intro X
    induction X generalizing A with
    | z => exact fun _ => hb
    | psi s y c _ _ ih =>
      intro hm
      have hx := hm (psi s y z) (by simp [summands])
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp hx
      have hsingle := (ho _ ha).1
      have child := cl_mem_children ha
      have cnt : Counted M k a := of_decide_eq_true (List.mem_filter.mp ha).2
      have small := (h.rank _ hl).2.1 _ child cnt.1 cnt.2
      have he := (output h hh (mem_children child).2 (small.trans hr)).1
      rw [eq] at hsingle he
      obtain ⟨rfl,rfl,_⟩ := psi.inj he
      obtain ⟨zero,le,same⟩ := one_child_le H h hh prev hk rise hz hr ha
      have bound (q) (hq : q ∈ summands (step v e w b z)) :=
        (psi_lt_psi_z_iff.mpr (.inl (le.trans_lt lower)) :
          psi ((valuation M).v a) (argAt M a) z < psi w b z).trans_le (floor hot q hq)
      rw [spArg_cons]
      apply ih _ _ (fun q hq => hm q (by simp [summands,hq]))
      unfold step
      split
      · rename_i trig
        have ge := le_of_not_gt (not_lt_of_trig trig.2)
        exact rewrite_below hsingle bound (no _ ha zero (same ge) (le.antisymm ge))
      exact add_below hb bound
  exact aux _ ((z_le _).trans_lt (lt_step hot z)) _ (summands_sumN_sub (List.forall_mem_map.mpr ho))

#print axioms one_child_reaches
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
