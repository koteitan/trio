import Inverse.VaultReturnFinalCases

/-! # A new high summand after the cut requires an old subtree on the left -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem large_shape (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (hi : i < M.length) (hz : entry M 2 i = 0)
    (hk : k ∈ CL M i) (big : LargeAt ((valuation M).v i) ((valuation M).o k)) :
    entry M 1 i < entry M 1 k ∧ entry M 2 k = 1 := by
  have hc := cl_mem_children hk
  have hl := (mem_children hc).2
  have rank := rank_at_child h hk
  have sub := (h.rank _ hl).1.trans rank
  unfold LargeAt at big
  rw [(output h hh hl (rank.trans hr)).1,lev_psi] at big
  have gt := (lt_add_principal _ _ _).trans_le big
  have high : entry M 1 i < entry M 1 k := by
    by_contra! low
    have bot : entry M 2 k = 0 := of_not_not fun hn => low.not_gt (row_two H.std hk hn)
    rcases low.lt_or_eq with lt|eq
    · exact gt.not_ge (child_below_parent H h hh prev hc sub hr lt).le
    exact gt.not_ge (same_level_bound H h hh prev hz bot eq hc sub hr)
  refine ⟨high,?_⟩
  by_contra ne
  have := (sInvXJ_std H.std.1 H.std.2).1.z2 k
  rw [raised_one H h hc ((h.rank _ hi).1.trans hr) (by omega) high] at big
  exact big.not_gt (add_lt_add_left _ (by decide))


theorem Fit.direct_drop (hs : standard M) (g : Fit M x i r t)
    (gap : HeartGap M x i r t) (left : x+t ∈ children M x)
    (path : Anc0 M i (i+t)) :
    i+t ∈ children M i ∧ ¬ (entry M 1 i < entry M 1 (i+t) ∧ entry M 2 (i+t) = 1) := by
  have X := (sInvXJ_std hs.1 hs.2).1
  have := g.before
  have := gap.size
  have := g.depth
  have := gap.pos
  have := X.r0p _ _ (mem_children_iff.mp left).2
  have := X.r1s _ _ (mem_children_iff.mp left).2
  have := X.z2 (x+t)
  have mid := g.same.middle g.pos
  simp only [Nat.add_zero,if_pos (le1_self (by omega : x < M.length))] at mid
  have hd := gap.drop
  rw [entry_col M (i+t)] at hd
  simp only [heartCol,TRIO.collt] at hd
  obtain ⟨k,hk,ha⟩ := child_toward path (by omega) gap.size
  have := X.r0p _ _ (mem_children_iff.mp hk).2
  obtain rfl : k = i+t := by
    by_contra h
    have := anc0_e0_lt ha h
    omega
  exact ⟨hk,by split at hd <;> omega⟩

theorem new_deep (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (hz : entry M 2 i = 0)
    (g : Fit M x i r t) (gap : HeartGap M x i r t)
    (left : HighBranch M x b) (le : x+t ≤ b)
    (hk : k ∈ CL M i) (new : k ∉ CL (M.take (i+t)) i)
    (big : LargeAt ((valuation M).v i) ((valuation M).o k)) :
    ∃ c ∈ children M x, c < x+t ∧ Anc0 M c (x+t) ∧
      entry M 1 c = entry M 1 x+1 ∧ entry M 2 c = 1 := by
  have := gap.pos
  have := gap.size
  have := g.before
  have path := anc_between left.path (x+t) (by omega) le
  obtain ⟨c,hc,ha⟩ := child_toward path (by omega) (by omega)
  refine ⟨c,hc,lt_of_le_of_ne ha.le ?_,ha,left.high _ hc (ha.le.trans le)⟩
  intro eq
  subst c
  have grow : CL M i ≠ CL (M.take (i+t)) i := fun e => new (e ▸ hk)
  have active := growing_list H.std hv (by omega) gap.size grow
  obtain ⟨hc',hn⟩ := g.direct_drop H.std gap hc active
  have late : i+t ≤ k := le_of_not_gt fun h' => new (cl_earlier hc' hk h')
  obtain ⟨high,top⟩ := large_shape H h hh prev hr (by omega) hz hk big
  have X := (sInvXJ_std H.std.1 H.std.2).1
  have he := t_child_col X (mem_children_iff.mp (cl_mem_children hk)).2
    (mem_children (cl_mem_children hk)).2 top high hc' late
  exact hn ⟨high.trans_eq (e1_of_col he).symm,(e2_of_col he).trans top⟩


#print axioms new_deep
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
