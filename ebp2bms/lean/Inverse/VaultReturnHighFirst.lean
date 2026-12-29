import Inverse.VaultReturnFullLevel

/-! # A counted high grandchild configuration must start at the first child -/
namespace Ytosk.Inverse.Extension.Walk.Ranked.Cut
open T Forest V3Main.SeedPF ACpF Relay ReturnTree AT0 Divergence
open Principal (standard)
variable {M : Mat} {d i j p n k c m a b x y q s t u : Nat} {rk : Bool → Nat → Nat}
  {r : Nat}



theorem high_topped (hs : standard M) (h : High M c) : topped M c = true := by
  obtain ⟨u,k,hu,he,hk,hl⟩ := h
  have last := ((sInvXJ_std hs.1 hs.2).1.loc.2.2.2 _ _ _ hu he hk hl).2.2.2
  rw [topped,last]
  exact decide_eq_true he

theorem high_first (hs : standard M) (h : High M c) (hc : c ∈ CL M i)
    (mid : entry M 1 i < entry M 1 c) (top : entry M 2 c = 1) : c = i+1 := by
  have child := cl_mem_children hc
  have first := first_child child
  have := (mem_children child).1
  by_contra ne
  obtain ⟨d,A,B,he⟩ := pred_split (children_sorted M i) first child (by omega)
  obtain ⟨lt,hd,_,no⟩ := split_consec (children_sorted M i) he
  have X := (sInvXJ_std hs.1 hs.2).1
  have nn : Neighbors M i d c :=
    ⟨hd,child,lt,fun e hm l => le_of_not_gt fun e' => no e hm ⟨l,e'⟩,
      t_child_col X (mem_children_iff.mp child).2 (mem_children child).2 top mid hd lt.le,mid,top⟩
  obtain ⟨b,k,hb,_,hk,_,jump⟩ := high_links hs nn (high_left hs nn h)
  have cnt : Counted M i c := of_decide_eq_true (List.mem_filter.mp hc).2
  exact cnt.2 ⟨List.any_eq_true.mpr ⟨k,List.mem_range.mpr (mem_children hk).2,decide_eq_true jump⟩,
    high_topped hs h⟩

theorem high_alone (hs : standard M) (h : High M c) {D R : List Nat}
    (he : CL M i = D ++ c::R) (mid : entry M 1 i < entry M 1 c)
    (top : entry M 2 c = 1) : D = [] := by
  have hc : c ∈ CL M i := by simp [he]
  have first := high_first hs h hc mid top
  have ord := cl_sorted M i
  rw [he] at ord
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro b hb
  have mb : b ∈ CL M i := by rw [he];exact List.mem_append_left _ hb
  have := (mem_children (cl_mem_children mb)).1
  have := (List.pairwise_append.mp ord).2.2 _ hb _ List.mem_cons_self
  omega


#print axioms high_first
#print axioms high_alone
end Ytosk.Inverse.Extension.Walk.Ranked.Cut
