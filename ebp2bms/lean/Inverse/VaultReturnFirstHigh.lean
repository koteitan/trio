import Inverse.VaultReturnSlotOrder

/-! # An actual final reversal contains a shared maximal first child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



structure FirstHigh (M : Mat) (i : Nat) : Prop where
  child : i+1 ∈ children M i
  mid : entry M 1 (i+1) = entry M 1 i+1
  top : entry M 2 (i+1) = 1

theorem first_high_of_child (hs : standard M) (hc : k ∈ children M i)
    (high : entry M 1 i < entry M 1 k) (top : entry M 2 k = 1) : FirstHigh M i := by
  have first := first_child hc
  have X := (sInvXJ_std hs.1 hs.2).1
  have le := AQS.sib_colLe X.loc.1 first hc (mem_children hc).1
  rw [entry_col M k,entry_col M (i+1)] at le
  simp only [colLe] at le
  have := X.r0p _ _ (mem_children_iff.mp first).2
  have := X.r0p _ _ (mem_children_iff.mp hc).2
  have := X.r1s _ _ (mem_children_iff.mp first).2
  have := X.z2 (i+1)
  exact ⟨first,by omega,by omega⟩

theorem high_of_loss (H : Data M p)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true i)) (hr : rk true i < rk true n)
    (hi : i < M.length) (hz : entry M 2 i = 0)
    {L : List T} (loss : HighLoss ((valuation M).v i) L (kids M i)) :
    FirstHigh M i := by
  obtain ⟨e,R,eq,big⟩ := loss.head (earlier_row h hh hi hr)
  have mem : e ∈ kids M i := by rw [eq];simp
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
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
  apply first_high_of_child H.std hc high
  by_contra ne
  have := (sInvXJ_std H.std.1 H.std.2).1.z2 k
  rw [raised_one H h hc ((h.rank _ hi).1.trans hr) (by omega) high] at big
  exact big.not_gt (add_lt_add_left _ (by decide))

theorem Fit.long (hs : standard M) (v : Fit M x i r t) (left : FirstHigh M x)
    (right : FirstHigh M i) : 1 < t := by
  have := (mem_children right.child).2
  by_contra! le
  have gap := v.stop.resolve_left (by omega)
  obtain rfl : t = 1 := by have := gap.pos;omega
  have X := (sInvXJ_std hs.1 hs.2).1
  have := X.r0p _ _ (mem_children_iff.mp left.child).2
  have := X.r0p _ _ (mem_children_iff.mp right.child).2
  have := left.mid
  have := left.top
  have := right.mid
  have := right.top
  have := v.depth
  have mid := v.same.middle v.pos
  simp only [Nat.add_zero,if_pos (le1_self (v.before.trans (by omega : i < M.length)))] at mid
  have drop := gap.drop
  rw [entry_col M (i+1)] at drop
  simp only [heartCol,TRIO.collt] at drop
  split at drop <;> omega


#print axioms high_of_loss
#print axioms Fit.long
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
