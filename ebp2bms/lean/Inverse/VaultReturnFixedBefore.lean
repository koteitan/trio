import Inverse.VaultReturnFixedIndex

/-! # Terms before a counted high child are fixed below its level -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



variable {U : T} {A R : List Nat}

theorem fixed_before (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (ht : Twins M (valuation M)) (hz : entry M 2 i = 0)
    (hc : c ∈ CL M i) (high : entry M 1 i < entry M 1 c) (top : entry M 2 c = 1)
    (u : isOT U = true) (lt : (valuation M).v i < U)
    (abs : Absorbs ((valuation M).v i) U) (lo : U < (valuation M).v c)
    (hd : d ∈ children M i) (le : d < c) :
    sh ((valuation M).v i) U ((valuation M).o d) = (valuation M).o d := by
  obtain ⟨X,J⟩ := sInvXJ_std hs.1 hs.2
  obtain ⟨rk,hr⟩ := rk_std hs.1 hs.2
  have child := cl_mem_children hc
  refine tg_child_fix X J (consistent hs.1 hs.2) hg hr (mem_children_iff.mp child).2
    (mem_children child).2 top high hz u lt abs
    (fun _ h h' _ => lo.trans_le (twins_le X ht h child h' high top)) ?_ hd le
  intro j hj _
  have cnt : Counted M i c := of_decide_eq_true (List.mem_filter.mp hc).2
  apply fixed_index hs hv hg hz child high top _ u lt abs lo
  intro e
  apply cnt.2
  refine ⟨?_,e⟩
  exact List.any_eq_true.mpr ⟨j,List.mem_range.mpr (by have := upg_lt_len hj;omega),decide_eq_true hj⟩

theorem fixed_take (hs : standard M) (hv : Prior M) (hg : Good3 M (valuation M))
    (ht : Twins M (valuation M)) (hz : entry M 2 i = 0) (hl : t ≤ M.length)
    (he : CL (M.take t) i = A ++ c::R) (high : entry M 1 i < entry M 1 c)
    (top : entry M 2 c = 1) (u : isOT U = true) (lt : (valuation (M.take t)).v i < U)
    (abs : Absorbs ((valuation (M.take t)).v i) U) (lo : U < (valuation (M.take t)).v c) :
    (A.map (valuation (M.take t)).o).map (sh ((valuation (M.take t)).v i) U) =
      A.map (valuation (M.take t)).o := by
  obtain ⟨S,full,values,root⟩ := extend hs hv hl he
  have child : c ∈ CL (M.take t) i := by simp [he]
  have mem : c ∈ CL M i := by simp [full]
  have hc := (mem_children (cl_mem_children child)).2
  rw [List.length_take] at hc
  have bound : (valuation (M.take t)).v c ≤ (valuation M).v c := by
    rcases hl.lt_or_eq with h|rfl
    · obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M.length ≠ 0)
      have e := (Truncation.erase hs hp.symm hg (hv p (by omega)).1.1.ot_o).2 c (by omega)
      exact (prior_v_le hs hv (by omega) (by omega) (by omega : p < M.length)).trans e.2
    simp
  rw [← values,← root]
  rw [← root] at lt abs
  rw [List.map_map]
  apply List.map_congr_left
  intro d hd
  have ord := cl_sorted M i
  rw [full] at ord
  have hd' : d ∈ CL M i := by rw [full];exact List.mem_append_left _ hd
  exact fixed_before hs hv hg ht hz mem high top u lt abs (lo.trans_le bound)
    (cl_mem_children hd') ((List.pairwise_append.mp ord).2.2 _ hd _ List.mem_cons_self)


#print axioms fixed_before
#print axioms fixed_take
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
