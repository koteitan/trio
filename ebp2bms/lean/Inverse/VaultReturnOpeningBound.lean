import Inverse.VaultReturnOpeningFull

/-! # A low right leaf cannot reach the first term on the left -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {R : List T}

theorem OpeningPair.leaf_bound (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (prev : Before M p rk (rk true a)) (hr : rk true a < rk true n)
    (f : OpeningPair M x a y u m) (fit : Fit M x a r u) (gap : HeartGap M x a r u)
    (hy : x+u < y) (hl : y < M.length) (same : kids M a = kids (M.take (a+u)) a ++ R)
    (guard : TRIO.le1 M b a) (low : entry M 1 (a+u) ≤ entry M 1 b) :
    (valuation (M.take y)).v (x+u) ≤ (valuation M).v b := by
  have := fit.before
  have := gap.size
  have := f.high
  have := f.left.old
  have hv' := f.full H hv h hh hr gap same
  have right := f.visible H.std fit gap
  have right_rank := rank_at_child h f.counted
  have sm := right_rank.trans hr
  have hc := (mem_children f.child).2
  have gp := le1_par1_up guard (par1_of_child (mem_children_iff.mp f.child).2 (by omega)) hc
  have small : (valuation M).v b < (valuation M).v (a+m) := by
    have := (row_one guard).le
    have := (mem_children f.child).1
    exact strict_guard h gp (by omega) ((h.rank _ hc).1.trans sm)
  obtain ⟨leaf,_,le,_⟩ := f.drop H.std fit gap
  obtain ⟨L,eq⟩ := right.first H.std gap.size
  have bound (k) (hk : k ∈ CL M (a+m)) : (valuation M).v k ≤ (valuation M).v b := by
    have lo : a+u ≤ k := by
      have ord := cl_sorted M (a+m)
      rw [eq] at hk ord
      rcases List.mem_cons.mp hk with rfl|mem
      · exact le_rfl
      exact ((List.pairwise_cons.mp ord).1 k mem).le
    have child := cl_mem_children hk
    have := child_mid H.std leaf child lo
    exact child_ceiling H h hh (fun nn sl => prev nn (sl.trans right_rank)) gp child
      ((h.rank _ (mem_children child).2).1.trans (rank_at_child h hk)) sm (by omega) (by omega)
  obtain ⟨lf,bot,_⟩ := f.left.leaf H.std (by omega)
  have st := Sibling.take (i:=y) H.std
  have cons := consistent st.1 st.2
  have good := (hv _ hl).1.1
  have lo := counted_floor cons good (zero_take lf bot hy)
  have order := f.order
  rw [o_cl_eq cons good (by rw [List.length_take];omega : x+m < (M.take y).length),
    (output h hh hc sm).1] at order
  by_contra! lt
  apply order.not_gt
  apply psi_lt_psi_z_iff.mpr
  refine .inr ⟨hv',lt_of_lt_of_le ?_ lo⟩
  unfold t2B
  change _ < step ((valuation M).v (a+m)) z ((valuation (M.take y)).v (x+u)) z z
  apply smaller (isOT_psi_zz (good.ot_v _ (by rw [List.length_take];omega)))
    _ (List.forall_mem_map.mpr (output h hh hc sm).2)
  intro s t mem
  obtain ⟨k,hk,e⟩ := List.mem_map.mp mem
  have ev := (output h hh (mem_children (cl_mem_children hk)).2 ((rank_at_child h hk).trans sm)).1
  rw [e] at ev
  have sub := (psi.inj ev).1.trans_le (bound k hk)
  exact ⟨psi_lt_psi_z_iff.mpr (.inl (sub.trans_lt lt)),fun _ ge => ((sub.trans_lt small).not_ge ge).elim⟩


#print axioms OpeningPair.leaf_bound
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
