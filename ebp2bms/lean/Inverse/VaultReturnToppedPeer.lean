import Inverse.VaultReturnRevealShape

/-! # Siblings to the right of a topped column have a direct upper bound -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem sibling_chain (hs : standard M) (hv : Prior M)
    (hd : d ∈ children M i) (hj : j ∈ children M i) (lt : d < j)
    (he : col M d = col M j) :
    EqBlock M d j (M.length-j) ∨ ∃ t, Chain M d j t := by
  by_cases full : EqBlock M d j (M.length-j)
  · exact .inl full
  obtain ⟨t,g⟩ := gap hs hd hj lt full
  have pos : 0 < t := by
    by_contra! h
    obtain rfl : t = 0 := by omega
    have drop := g.drop
    rw [colLtB,decide_eq_true_eq,Nat.add_zero,Nat.add_zero,he] at drop
    omega
  have X := (sInvXJ_std hs.1 hs.2).1
  have hz : entry M 0 d = entry M 0 j := by
    rw [X.r0p _ _ (mem_children_iff.mp hd).2,X.r0p _ _ (mem_children_iff.mp hj).2]
  refine .inr ⟨t,Chain.base hs ⟨lt,pos,g.size,?_,?_,synced hs hv hd hj g,.inl ⟨i,hd,hj,g⟩⟩⟩
  · intro a ha
    have e := g.same a ha
    rw [col_eq_entries,col_eq_entries,Prod.mk.injEq,Prod.mk.injEq] at e
    exact ⟨by omega,e.2⟩
  have drop := g.drop
  rw [colLtB,decide_eq_true_eq,entry_col M (d+t)] at drop
  simpa only [translateCol,hz,Nat.sub_self,Nat.add_zero,TRIO.collt] using drop

theorem topped_out (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hx : x < u) (hu : u < M.length) (ht : topped M x = true)
    (hr : rk false x < rk true n) :
    (valuation (M.take u)).o x ≤ Om ((valuation M).v x) := by
  have := H.len
  have hs := Sibling.take (i:=u) H.std
  have hxu : x < (M.take u).length := by rw [List.length_take];omega
  have hg := (hv _ hu).1.1
  have em : CL (M.take u) x = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    have cnt : Counted (M.take u) x k := of_decide_eq_true (List.mem_filter.mp hk).2
    have child := cl_mem_children hk
    rw [children_take,List.mem_filter] at child
    exact cnt.1 (by rw [col_take M (of_decide_eq_true child.2 : k < u),bump_take M hx]
                    exact bump_of_topped H.std child.1 ht)
  rw [o_cl_eq (consistent hs.1 hs.2) hg hxu,em]
  exact le_psi_sub ((prior_v_le H.std hv hx (by omega : u ≤ p) (by omega)).trans
    ((grow H h hh (by omega : x < p)).2 hr))

theorem topped_peer (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (low : BelowRank M rk r) (hx : x ∈ children M i) (hk : k ∈ children M i)
    (lt : x < k) (he : col M x = col M k) (ht : topped M x = true)
    (hr : rk false x < rk true n) (hk' : rk true k < r) :
    (valuation M).o k ≤ Om ((valuation M).v x) := by
  have := (mem_children hk).2
  rcases sibling_chain H.std hv hx hk lt he with full|⟨t,g⟩
  · rw [(repeated_eq H.std hv hx hk lt full).1]
    exact topped_out H hv h hh (by omega) (by omega) ht hr
  have := g.size
  exact (show (valuation M).o k ≤ (valuation (M.take (x+t+1))).o x
    from low g true 0 g.pos hk').trans (topped_out H hv h hh (by omega) (by omega) ht hr)

#print axioms topped_peer
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
