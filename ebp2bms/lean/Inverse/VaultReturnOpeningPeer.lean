import Inverse.VaultReturnOpeningSlot

/-! # No later sibling can pass the revealed term with the old row intact -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {R : List T} {S : List Nat}

theorem hidden_ceiling (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true i < rk true n)
    (hc : c ∈ children M i) (high : entry M 1 c = entry M 1 i + 1)
    (old : c < u) (hl : u < M.length) (top : topped M c = true)
    (hidden : c ∉ CL (M.take u) i) (same : kids M i = kids (M.take u) i ++ R)
    (ct : c < t) (tl : t < M.length) :
    (valuation (M.take t)).o c ≤ Om ((valuation (M.take u)).v c) := by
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
  rcases le_total t u with le|le
  · exact prior_v_le H.std hv ct le hl
  exact (stable_jump_full H hv h hh hr hc (unseen_child H.std hc high old hidden).1 old le tl same).ge

theorem first_hidden (H : Data M p) (hv : Prior M)
    (h : Ready M (valuation M) rk n) (hh : Earlier M (valuation M) rk n)
    (hr : rk true i < rk true n) (low : BelowRank M rk r) (le : rk true i ≤ r)
    (hc : c ∈ children M i) (high : entry M 1 c = entry M 1 i + 1)
    (old : c < u) (hl : u < M.length) (hidden : c ∉ CL (M.take u) i)
    (same : kids M i = kids (M.take u) i ++ R) (eq : CL M i = CL (M.take u) i ++ k::S)
    (col' : col M c = col M k)
    (big : Om ((valuation (M.take u)).v c) < (valuation M).o k) : c = k := by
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
  rcases sibling_chain H.std hv hc child lt col' with full|⟨t,g⟩
  · rw [(repeated_eq H.std hv hc child lt full).1]
    exact hidden_ceiling H hv h hh hr hc high old hl top hidden same (by omega) (by omega)
  have := g.size
  exact (show (valuation M).o k ≤ (valuation (M.take (c+t+1))).o c
    from low g true 0 g.pos ((rank_at_child h hk).trans_le le)).trans
      (hidden_ceiling H hv h hh hr hc high old hl top hidden same (by omega) (by omega))

theorem Opened.above (hs : standard M) (hv : Prior M) (f : Opened M i c u)
    (hu : u < b) (hl : b < M.length) :
    Om ((valuation (M.take b)).v c) < (valuation (M.take b)).o c := by
  obtain ⟨child,hz,_⟩ := f.leaf hs (by omega)
  have := f.old
  have st := Sibling.take (i:=b) hs
  have hg := (hv _ hl).1.1
  have cons := consistent st.1 st.2
  rw [o_cl_eq cons hg (by rw [List.length_take];omega : c < (M.take b).length)]
  have floor := counted_floor cons hg (zero_take child hz hu)
  exact psi_lt_psi_z_iff.mpr (.inr ⟨rfl,(z_lt_psi _ _ _).trans_le floor⟩)


#print axioms first_hidden
#print axioms Opened.above
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
