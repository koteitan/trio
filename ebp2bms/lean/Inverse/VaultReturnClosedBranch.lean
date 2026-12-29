import Inverse.VaultReturnLocalStill

/-! # Closing the subtree just before the next sibling -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



namespace BranchExit
variable (f : BranchExit M i d c) (hl : c+1 < M.length)
include f hl

theorem bounded (path : Anc0 M d k) : k ≤ c := by
  by_contra! lt
  have := f.path.le
  exact not_anc_sib f.child (f.out.resolve_left hl.ne).1 (by omega)
    (anc_between path _ (by omega) lt)

theorem closed (path : Anc0 M d k) :
    children (M.take (c+1)) k = children M k := by
  rw [children_take,List.filter_eq_self]
  exact fun j h => decide_eq_true (Nat.lt_succ_of_le (f.bounded hl (path.trans (anc0_of_child h))))

theorem list_eq (hs : standard M) (hv : Prior M) (path : Anc0 M d k) :
    CL (M.take (c+1)) k = CL M k := by
  obtain ⟨D,eq⟩ := cl_extend hs hv hl.le k
  cases D with
  | nil => simpa using eq.symm
  | cons j D =>
    have hj : j ∈ CL M k := by simp [eq]
    have ch := cl_mem_children hj
    have := f.bounded hl (path.trans (anc0_of_child ch))
    have := (mem_children ch).1
    have cnt : Counted M k j := of_decide_eq_true (List.mem_filter.mp hj).2
    have old : j ∈ CL (M.take (c+1)) k := by
      apply List.mem_filter.mpr
      refine ⟨by rw [f.closed hl path];exact ch,decide_eq_true ?_⟩
      unfold Counted topped
      rw [col_take M (by omega),bump_take M (by omega),f.closed hl (path.trans (anc0_of_child ch))]
      refine ⟨cnt.1,fun he => cnt.2 ⟨?_,?_⟩⟩
      · obtain ⟨x,hx,hx'⟩ := (isUpg_take M hl.le j).mp he.1
        unfold isUpg
        exact List.any_eq_true.mpr ⟨x,List.mem_range.mpr (by omega),decide_eq_true hx'⟩
      unfold topped
      have top := he.2
      cases e : (children M j).getLast? with
      | none => rfl
      | some x =>
        have := f.bounded hl ((path.trans (anc0_of_child ch)).trans
          (anc0_of_child (List.mem_of_getLast? e)))
        simp only [e] at top
        rw [col_take M (by omega),bump_take M (by omega)] at top
        exact top
    have ord := cl_sorted M k
    rw [eq] at ord
    exact (lt_irrefl j ((List.pairwise_append.mp ord).2.2 _ old _ List.mem_cons_self)).elim

omit hl in
theorem old_child : d ∈ children (M.take (c+1)) i := by
  rw [children_take,List.mem_filter]
  exact ⟨f.child,decide_eq_true (Nat.lt_succ_of_le f.path.le)⟩

theorem outside (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (mid : entry M 1 i < entry M 1 d) (br : HighBranch M i x) (le : c+1 ≤ x) :
    (valuation (M.take (c+1))).v c < (valuation M).v c := by
  have := f.path.le
  have := (mem_children f.child).1
  have hp := par1_of_child (mem_children_iff.mp f.child).2 mid
  have root := read_prefix hs hv (by omega : d < c+1) (by omega : i < d) hl.le
    (.inl (by rw [par_take M 1 _ (by omega)];exact hp))
  obtain ⟨child,jump⟩ := f.out.resolve_left hl.ne
  obtain ⟨high,bot⟩ := br.high _ child le
  obtain ⟨W,_,level,lo⟩ := branch_level hs hg child (by omega) bot
  have st := Sibling.take (i:=c+1) hs
  have ot := hg.ot_v i (by omega)
  have := par1_entry_lt f.par
  have eq := v_upg_eq (consistent hs.1 hs.2) f.size (by omega) f.bot jump (vOpt_ot hg f.size)
    (fun _ _ _ _ h => hg.ot_o _ (mem_children h).2)
  have cp : c < (M.take (c+1)).length := by rw [List.length_take];omega
  have last : upg (M.take (c+1)) c = none := by unfold upg;rw [if_pos (by rw [List.length_take];omega)]
  rw [(consistent st.1 st.2 _ cp).2,vRhs,entry_take M 1 (by omega),entry_take M 2 (by omega),
    if_neg (by omega),if_pos f.bot,par_take M 1 _ (by omega),f.par,last,eq,level]
  change sf (add ((valuation (M.take (c+1))).v i) one) < _
  rw [root,sf_ot (isOT_add ot isOT_one)]
  exact add_lt_add_left _ ((by decide : one < omega one).trans_le lo)

end BranchExit


#print axioms BranchExit.list_eq
#print axioms BranchExit.outside
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
