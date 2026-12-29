import Inverse.VaultReturnLeafImpossible

/-! # Identify a newly exposed summand using its full index -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



open Cut.BumpAt
variable {S : List Nat}

theorem hidden_current (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (small : rk false c < rk true n) (top : topped M c = true)
    (ct : c < t) (tl : t < M.length) :
    (valuation (M.take t)).o c ≤ Om ((valuation M).v c) := by
  have st := Sibling.take (i:=t) H.std
  have hg := (hv _ tl).1.1
  have em : CL (M.take t) c = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    have cnt : Counted (M.take t) c k := of_decide_eq_true (List.mem_filter.mp hk).2
    have child := cl_mem_children hk
    rw [children_take,List.mem_filter] at child
    exact cnt.1 (by rw [col_take M (of_decide_eq_true child.2 : k < t),bump_take M ct]
                    exact bump_of_topped H.std child.1 top)
  rw [o_cl_eq (consistent st.1 st.2) hg (by rw [List.length_take];omega : c < (M.take t).length),em]
  apply le_psi_sub

  have := H.len
  exact (prior_v_le H.std hv ct (by omega : t ≤ p) (by omega)).trans
    ((grow H h hh (by omega : c < p)).2 small)

theorem first_at_full (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true i < rk true n) (low : Broad.BelowRank M rk r) (le : rk true i ≤ r)
    (hc : c ∈ children M i) (high : entry M 1 c = entry M 1 i + 1)
    (old : c < u) (hl : u < M.length) (hidden : c ∉ CL (M.take u) i)
    (small : rk false c < rk true n) (eq : CL M i = CL (M.take u) i ++ k::S)
    (col' : col M c = col M k)
    (big : Om ((valuation M).v c) < (valuation M).o k) : c = k := by
  have bound := first_new H.std hv hc old hl.le le_rfl
    (by rw [List.take_length];exact eq : CL (M.take M.length) i = CL (M.take u) i ++ k::S)
  by_contra ne
  have lt := lt_of_le_of_ne bound ne
  have hk : k ∈ CL M i := by simp [eq]
  have child := cl_mem_children hk
  have := (mem_children child).2
  have top : topped M c = true := by
    have nc : ¬ Counted M i c := by
      intro cnt
      have mem : c ∈ CL M i := List.mem_filter.mpr ⟨hc,decide_eq_true cnt⟩
      have ord := cl_sorted M i
      rw [eq] at mem ord
      have tail := (List.mem_append.mp mem).resolve_left hidden
      exact lt.not_gt ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _
        ((List.mem_cons.mp tail).resolve_left ne))
    exact ((not_counted_iff nc).resolve_left (by intro he;have := bump_e1 he;omega)).2
  apply big.not_ge
  rcases Broad.sibling_chain H.std hv hc child lt col' with full|⟨t,g⟩
  · rw [(repeated_eq H.std hv hc child lt full).1]
    exact hidden_current H hv h hh small top (by omega) (by omega)
  have := g.size
  exact (show (valuation M).o k ≤ (valuation (M.take (c+t+1))).o c
    from low g true 0 g.pos ((rank_at_child h hk).trans_le le)).trans
      (hidden_current H hv h hh small top (by omega) (by omega))



variable {z' : Nat}
theorem BumpEnd.zero_left (hs : standard M) (hv : Prior M)
    (f : BumpEnd M p n rk x b i a r u m z')
    (leaf : x+u ∈ children M (x+z') ∧ entry M 2 (x+u) = 0) :
    FirstZero M x (x+z') (x+u) := by
  have frame := f.frame
  have := frame.inside
  have := frame.len
  obtain ⟨mid,top⟩ := frame.source.high _ frame.left (by omega)
  refine ⟨frame.left,by omega,mid,top,?_,leaf.1,leaf.2,(sInvXJ_std hs.1 hs.2).1.loc.2.1 _ _ top leaf.1⟩
  apply empty_top (Sibling.take hs) (by rw [entry_take M 2 (by omega),top])
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  have eq := mem_bumps.mp (show c ∈ BumpAt.bumps (M.take (x+u)) (x+z') by
    rw [(frame.common hs hv).1];exact cl_mem_children hc)
  exact (show Counted _ _ _ from of_decide_eq_true (List.mem_filter.mp hc).2).1 eq.2

theorem FirstZero.above (hs : standard M) (hv : Prior M) (f : FirstZero M i c u)
    (hu : u < b) (hl : b < M.length) :
    Om ((valuation (M.take b)).v c) < (valuation (M.take b)).o c := by
  obtain ⟨child,hz,_⟩ := f.leaf
  have := f.old
  have st := Sibling.take (i:=b) hs
  have hg := (hv _ hl).1.1
  have cons := consistent st.1 st.2
  rw [o_cl_eq cons hg (by rw [List.length_take];omega : c < (M.take b).length)]
  have floor := counted_floor cons hg (zero_take child hz hu)
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(z_lt_psi _ _ _).trans_le floor⟩)




theorem BumpEnd.visible (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true a < rk true n) (f : BumpEnd M p n rk x b i a r u m z')
    (leaf : x+u ∈ children M (x+z') ∧ entry M 2 (x+u) = 0)
    (mem : a+z' ∈ CL M a) (order : (valuation (M.take b)).o (x+z') ≤ (valuation M).o (a+z')) :
    VisiblePair M x a b u z' := by
  have frame := f.frame
  have := frame.inside
  have size := frame.gap.size
  obtain ⟨mid,top⟩ := frame.target.high _ frame.right (by omega)
  have empty : CL (M.take (a+u)) (a+z') = [] := by
    by_contra ne
    exact frame.inc.ne (index_fixed H.std hv size.le ne).symm
  have sm := (rank_at_child h mem).trans hr
  have left := f.zero_left H.std hv leaf
  have eq := frame.toIndexSlot.equal H.std hv h hr frame.source frame.target frame.len frame.size
    size frame.base f.balance
  refine ⟨left,mid,top,frame.right,?_,empty,mem,eq.symm,frame.above,order⟩
  apply growing_list H.std hv (by omega) size
  intro e
  have above := (left.above H.std hv frame.len frame.size).trans_le order
  rw [(output h hh (by omega) sm).1,e,empty,eq] at above
  exact lt_irrefl _ above


#print axioms first_at_full
#print axioms BumpEnd.visible
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
